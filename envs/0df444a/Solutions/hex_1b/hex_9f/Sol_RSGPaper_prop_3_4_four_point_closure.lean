-- Prove2me | solution 1 for RSGPaper.prop_3_4_four_point_closure
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-29T01:15:09.16894+00:00
-- url     : https://prove2.me/submissions/934b4d11-bb29-434d-84e7-64fed9984efe

import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.Tactic.Group
import Mathlib.Data.Fin.VecNotation
import Theorems.hex_f4.hex_37.Thm_RSGPaper_thm_3_2_supporting_subgroup_criterion
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

open RSGRecognition

set_option autoImplicit false

namespace RSGPaper.Prop34

open RSGPaper

variable {V : Type} (G : SimpleGraph V)

lemma le_kClosure (m : ℕ) (H : Subgroup (Equiv.Perm V)) : H ≤ kClosure m H :=
  fun g hg _ => ⟨g, hg, fun _ => rfl⟩

/-- Agreement of a closure element with an element of `H` on four points. -/
lemma agree4 {H : Subgroup (Equiv.Perm V)} {g : Equiv.Perm V} (hg : g ∈ kClosure 4 H)
    (a b c d : V) : ∃ h ∈ H, g a = h a ∧ g b = h b ∧ g c = h c ∧ g d = h d := by
  obtain ⟨h, hh, he⟩ := hg ![a, b, c, d]
  exact ⟨h, hh, he 0, he 1, he 2, he 3⟩

lemma kClosure_le_aut {H : Subgroup (Equiv.Perm V)} (hH : H ≤ GraphAut G) :
    kClosure 4 H ≤ GraphAut G := by
  intro g hg u v
  obtain ⟨h, hh, hu, hv, -, -⟩ := agree4 hg u v u v
  rw [hu, hv]
  exact hH hh u v

lemma edgeImage_val (f : GraphAut G) (e : G.edgeSet) :
    (edgeImage G f e).val = Sym2.map f.val e.val := rfl

/-- For every index `a` and point `x`, some element of `H` agrees with `g` on the index `a`
and on the points `x` and `σ_a x`. -/
lemma exists_agree {k : IndexKind} (hk : k ≠ IndexKind.vertex) {H : Subgroup (Equiv.Perm V)}
    (hH : H ≤ GraphAut G) (σ : IdxType G k → GraphAut G) (g : GraphAut G)
    (hg : g.val ∈ kClosure 4 H) (a : IdxType G k) (x : V) :
    ∃ h : GraphAut G, h.val ∈ H ∧ actK G k g a = actK G k h a ∧ g.val x = h.val x ∧
      g.val ((σ a).val x) = h.val ((σ a).val x) := by
  have edge_case : ∀ e : G.edgeSet, ∀ y z : V,
      ∃ h : GraphAut G, h.val ∈ H ∧ edgeImage G g e = edgeImage G h e ∧
        g.val y = h.val y ∧ g.val z = h.val z := by
    intro e y z
    obtain ⟨⟨u, v⟩, huv⟩ := Quot.exists_rep e.val
    obtain ⟨h, hh, hu, hv, hy, hz⟩ := agree4 hg u v y z
    refine ⟨⟨h, hH hh⟩, hh, ?_, hy, hz⟩
    apply Subtype.ext
    rw [edgeImage_val, edgeImage_val, ← huv]
    change Sym2.map g.val s(u, v) = Sym2.map h s(u, v)
    rw [Sym2.map_mk, Sym2.map_mk, hu, hv]
  cases k with
  | vertex => exact absurd rfl hk
  | edge => exact edge_case a x ((σ a).val x)
  | full =>
    cases a with
    | inl u =>
      obtain ⟨h, hh, hu, hx, hsx, -⟩ := agree4 hg u x ((σ (.inl u)).val x) u
      refine ⟨⟨h, hH hh⟩, hh, ?_, hx, hsx⟩
      change Sum.inl (g.val u) = Sum.inl (h u)
      rw [hu]
    | inr e =>
      obtain ⟨h, hh, he, hx, hsx⟩ := edge_case e x ((σ (.inr e)).val x)
      refine ⟨h, hh, ?_, hx, hsx⟩
      change Sum.inr (edgeImage G g e) = Sum.inr (edgeImage G h e)
      rw [he]

lemma supports_kClosure {k : IndexKind} (hk : k ≠ IndexKind.vertex)
    {H : Subgroup (Equiv.Perm V)} (hH : H ≤ GraphAut G) {σ : IdxType G k → GraphAut G}
    (hS : Supports G k H σ) : Supports G k (kClosure 4 H) σ := by
  refine ⟨fun a => le_kClosure 4 H (hS.1 a), ?_⟩
  intro g hg a
  apply Subtype.ext
  ext y
  obtain ⟨h, hh, hact, hx, hsx⟩ := exists_agree G hk hH σ g hg a (g.val⁻¹ y)
  rw [hact, hS.2 h hh a]
  have hgy : g.val (g.val⁻¹ y) = y := Equiv.apply_symm_apply _ _
  have hhy : h.val⁻¹ y = g.val⁻¹ y := by
    rw [Equiv.Perm.inv_eq_iff_eq, ← hx, hgy]
  change h.val ((σ a).val (h.val⁻¹ y)) = g.val ((σ a).val (g.val⁻¹ y))
  rw [hhy, hsx]

lemma normal_of_witness {k : IndexKind} (hk : k ≠ IndexKind.vertex)
    {H : Subgroup (Equiv.Perm V)} (hH : H ≤ GraphAut G) {σ : IdxType G k → GraphAut G}
    (hS : Supports G k H σ) (hW : witnessGroup G k σ = H) :
    ∀ g ∈ kClosure 4 H, ∀ h ∈ H, g * h * g⁻¹ ∈ H := by
  intro g hg h hh
  have hgA : g ∈ GraphAut G := kClosure_le_aut G hH hg
  have hS4 := supports_kClosure G hk hH hS
  rw [← hW] at hh ⊢
  induction hh using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    have := hS4.2 ⟨g, hgA⟩ hg a
    have hval := congrArg Subtype.val this
    rw [← show ((⟨g, hgA⟩ : GraphAut G) * σ a * (⟨g, hgA⟩ : GraphAut G)⁻¹).val =
      g * (σ a).val * g⁻¹ from rfl, ← hval]
    exact Subgroup.subset_closure ⟨_, rfl⟩
  | one => simp [(witnessGroup G k σ).one_mem]
  | mul x y _ _ hx hy =>
    have : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
    rw [this]
    exact (witnessGroup G k σ).mul_mem hx hy
  | inv x _ hx =>
    have : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
    rw [this]
    exact (witnessGroup G k σ).inv_mem hx

end RSGPaper.Prop34

namespace RSGPaper.Prop34Sharp

open RSGPaper

/-- Positions `I = 𝔽₂³`. -/
abbrev P := ZMod 2 × ZMod 2 × ZMod 2
/-- Vertices `I × L` with `L = 𝔽₂`. -/
abbrev X := P × ZMod 2

/-- The dot product, giving the linear part of an affine profile `I → 𝔽₂`. -/
def dot (l y : P) : ZMod 2 := l.1 * y.1 + l.2.1 * y.2.1 + l.2.2 * y.2.2

lemma dot_add (l y z : P) : dot l (y + z) = dot l y + dot l z := by
  simp only [dot, Prod.fst_add, Prod.snd_add]; ring

lemma dot_sub (l y z : P) : dot l (y - z) = dot l y - dot l z := by
  simp only [dot, Prod.fst_sub, Prod.snd_sub]; ring

lemma dot_zero_left (y : P) : dot 0 y = 0 := by simp [dot]

/-- All edges between distinct position blocks. -/
def Gr : SimpleGraph X where
  Adj p q := p.1 ≠ q.1
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- The map `(x, u) ↦ (x + a, u + f(x))` for the affine profile `f(x) = l·x + k`. -/
def amap (a l : P) (k : ZMod 2) (p : X) : X := (p.1 + a, p.2 + (dot l p.1 + k))

def aperm (a l : P) (k : ZMod 2) : Equiv.Perm X where
  toFun := amap a l k
  invFun := amap (-a) (-l) (dot l a - k)
  left_inv p := by
    simp only [amap, dot, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;> ring
  right_inv p := by
    simp only [amap, dot, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;> ring

lemma aperm_apply (a l : P) (k : ZMod 2) (p : X) : aperm a l k p = amap a l k p := rfl

lemma aperm_mul (a₁ l₁ a₂ l₂ : P) (k₁ k₂ : ZMod 2) :
    aperm a₁ l₁ k₁ * aperm a₂ l₂ k₂ = aperm (a₁ + a₂) (l₁ + l₂) (k₁ + k₂ + dot l₁ a₂) := by
  ext p <;>
  simp only [Equiv.Perm.mul_apply, aperm_apply, amap, dot, Prod.fst_add, Prod.snd_add] <;> ring

/-- The group `H` of shifts with affine label profiles. -/
def Haff : Subgroup (Equiv.Perm X) where
  carrier := {g | ∃ a l k, g = aperm a l k}
  one_mem' := ⟨0, 0, 0, by ext p <;> simp [aperm_apply, amap, dot]⟩
  mul_mem' := by
    rintro _ _ ⟨a₁, l₁, k₁, rfl⟩ ⟨a₂, l₂, k₂, rfl⟩
    exact ⟨_, _, _, aperm_mul a₁ l₁ a₂ l₂ k₁ k₂⟩
  inv_mem' := by
    rintro _ ⟨a, l, k, rfl⟩
    exact ⟨-a, -l, dot l a - k, Equiv.ext fun _ => rfl⟩

lemma Haff_le : Haff ≤ GraphAut Gr := by
  rintro _ ⟨a, l, k, rfl⟩ p q
  change (p.1 + a ≠ q.1 + a) ↔ p.1 ≠ q.1
  rw [ne_eq, ne_eq, add_left_inj]

lemma edgeImage_one' (e : Gr.edgeSet) : edgeImage Gr 1 e = e := by
  apply Subtype.ext
  change Sym2.map (fun x => x) e.val = e.val
  rw [Sym2.map_id', id_eq]

set_option maxRecDepth 100000 in
lemma char_two_inv : ∀ (x y : P) (α β : ZMod 2),
    amap (y - x) 0 (β - α) (y, β) = (x, α) := by
  decide

set_option maxRecDepth 100000 in
lemma char_two_invol : ∀ (a : P) (c : ZMod 2) (p : X), amap a 0 c (amap a 0 c p) = p := by
  decide

set_option maxRecDepth 100000 in
lemma key_labels : ∀ α β κ A B : ZMod 2,
    ((α + (A + κ) = α ∧ β + (B + κ) = β) ∨ (α + (A + κ) = β ∧ β + (B + κ) = α)) →
      B - A = 0 := by
  decide

/-- The pure shift with constant profile reversing the edge `{(x, α), (y, β)}`. -/
lemma criterion : CentralWitnessCriterion Gr IndexKind.edge Haff := by
  intro e
  obtain ⟨⟨u, v⟩, huv⟩ := Quot.exists_rep e.val
  have hadj : Gr.Adj u v := by
    have := e.property
    rw [← huv] at this
    exact this
  let f : GraphAut Gr := ⟨aperm (v.1 - u.1) 0 (v.2 - u.2), Haff_le ⟨_, _, _, rfl⟩⟩
  have hfu : f.val u = v := by
    change amap _ _ _ u = v
    simp only [amap, dot_zero_left, zero_add]
    ext <;> simp
  have hfv : f.val v = u := char_two_inv u.1 v.1 u.2 v.2
  have hff : f * f = 1 := by
    apply Subtype.ext
    ext p : 1
    exact char_two_invol _ _ p
  refine ⟨1, Haff.one_mem, f, ⟨_, _, _, rfl⟩, ?_, ?_⟩
  · change ValidAt Gr (.inr (edgeImage Gr 1 e)) f
    rw [edgeImage_one']
    refine ⟨hff, fun h1 => hadj ?_, ?_⟩
    · have : f.val u = u := by rw [h1]; rfl
      rw [hfu] at this
      exact congrArg Prod.fst this.symm
    · intro x y hxy
      rw [← huv, Sym2.eq_iff] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hfu, hfv⟩
      · exact ⟨hfv, hfu⟩
  · intro h hh hfix
    change edgeImage Gr h (edgeImage Gr 1 e) = edgeImage Gr 1 e at hfix
    rw [edgeImage_one'] at hfix
    obtain ⟨b, m, κ, hb⟩ := hh
    have hS := congrArg Subtype.val hfix
    change Sym2.map h.val e.val = e.val at hS
    rw [← huv, Sym2.map_mk, Sym2.eq_iff, hb] at hS
    have hdot : dot m (v.1 - u.1) = 0 := by
      rw [dot_sub]
      apply key_labels u.2 v.2 κ (dot m u.1) (dot m v.1)
      rcases hS with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congrArg Prod.snd h1, congrArg Prod.snd h2⟩
      · exact Or.inr ⟨congrArg Prod.snd h1, congrArg Prod.snd h2⟩
    apply Subtype.ext
    change aperm _ _ _ * h.val = h.val * aperm _ _ _
    rw [hb, aperm_mul, aperm_mul, hdot, dot_zero_left]
    congr 1 <;> ring

/-- The profile supported at the single position `(0, 1, 0)`. -/
def pp : P := (0, 1, 0)

def ind (y : P) : ZMod 2 := if y = pp then 1 else 0

def dfun (p : X) : X := (p.1, p.2 + ind p.1)

set_option maxRecDepth 100000 in
lemma dfun_invol : ∀ p : X, dfun (dfun p) = p := by decide

def dperm : Equiv.Perm X := ⟨dfun, dfun, dfun_invol, dfun_invol⟩

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Over `𝔽₂` an affine profile takes arbitrary values at three positions. -/
lemma interp : ∀ y₀ y₁ y₂ : P, ∃ m : P, ∃ κ : ZMod 2,
    dot m y₀ + κ = ind y₀ ∧ dot m y₁ + κ = ind y₁ ∧ dot m y₂ + κ = ind y₂ := by
  decide

lemma dperm_mem : dperm ∈ kClosure 3 Haff := by
  intro t
  obtain ⟨m, κ, h0, h1, h2⟩ := interp (t 0).1 (t 1).1 (t 2).1
  refine ⟨aperm 0 m κ, ⟨_, _, _, rfl⟩, ?_⟩
  intro i
  have hi : ∀ q : X, dot m q.1 + κ = ind q.1 → dperm q = aperm 0 m κ q := by
    intro q hq
    change (q.1, q.2 + ind q.1) = (q.1 + 0, q.2 + (dot m q.1 + κ))
    rw [hq, add_zero]
  fin_cases i
  · exact hi _ h0
  · exact hi _ h1
  · exact hi _ h2

lemma dperm_aut : dperm ∈ GraphAut Gr := fun _ _ => Iff.rfl

def u₀ : X := (0, 0)
def v₀ : X := ((1, 0, 0), 0)

set_option maxRecDepth 100000 in
lemma no_commute : ∀ (b m : P) (κ : ZMod 2), amap b m κ u₀ = v₀ →
    amap b m κ (pp, 1) ≠ dfun (amap b m κ (pp, 0)) := by
  decide

lemma no_closure_system : ¬ ∃ τ : IdxType Gr IndexKind.edge → GraphAut Gr,
    IsSystem Gr IndexKind.edge τ ∧ Supports Gr IndexKind.edge (kClosure 3 Haff) τ := by
  rintro ⟨τ, hτ, hS⟩
  have hadj : Gr.Adj u₀ v₀ := by
    show u₀.1 ≠ v₀.1
    decide
  let e₀ : Gr.edgeSet := ⟨s(u₀, v₀), hadj⟩
  let t := τ e₀
  have htu : t.val u₀ = v₀ := ((hτ.1 e₀).2.2 u₀ v₀ rfl).1
  let δ : GraphAut Gr := ⟨dperm, dperm_aut⟩
  have hδe : edgeImage Gr δ e₀ = e₀ := by
    apply Subtype.ext
    change Sym2.map dfun s(u₀, v₀) = s(u₀, v₀)
    rw [Sym2.map_mk]
    congr 1 <;> decide
  have hcomm := hS.2 δ dperm_mem e₀
  change τ (edgeImage Gr δ e₀) = δ * t * δ⁻¹ at hcomm
  rw [hδe] at hcomm
  -- `t` commutes with `δ` at the point `(pp, 0)`
  have hpt : t.val (dfun (pp, 0)) = dfun (t.val (pp, 0)) := by
    have := congrArg (fun g : GraphAut Gr => g.val (dfun (pp, 0))) hcomm
    change t.val (dfun (pp, 0)) = dfun (t.val (dperm.symm (dfun (pp, 0)))) at this
    rw [show dperm.symm (dfun (pp, 0)) = (pp, 0) from dfun_invol _] at this
    exact this
  -- `t` agrees with an element of `H` on three points
  obtain ⟨h, ⟨b, m, κ, rfl⟩, hagree⟩ := (hS.1 e₀) ![u₀, (pp, 0), (pp, 1)]
  have h0 : t.val u₀ = amap b m κ u₀ := hagree 0
  have h1 : t.val (pp, 0) = amap b m κ (pp, 0) := hagree 1
  have h2 : t.val (pp, 1) = amap b m κ (pp, 1) := hagree 2
  have hdp : dfun (pp, 0) = (pp, 1) := by decide
  rw [hdp, h2, h1] at hpt
  exact no_commute b m κ (h0 ▸ htu) hpt

/-- The sharpness example (Proposition 3.4, last paragraph, with `d = 3`, `r = 1`). -/
lemma sharp :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (H : Subgroup (Equiv.Perm V))
        (σ : IdxType G IndexKind.edge → GraphAut G),
      H ≤ GraphAut G ∧ IsSystem G IndexKind.edge σ ∧ Supports G IndexKind.edge H σ ∧
        ¬ ∃ τ : IdxType G IndexKind.edge → GraphAut G,
          IsSystem G IndexKind.edge τ ∧ Supports G IndexKind.edge (kClosure 3 H) τ := by
  obtain ⟨σ, hσ, hS⟩ :=
    ((thm_3_2_supporting_subgroup_criterion Gr IndexKind.edge).1 Haff Haff_le).mpr criterion
  exact ⟨X, inferInstance, Gr, Haff, σ, Haff_le, hσ, hS, no_closure_system⟩

end RSGPaper.Prop34Sharp

open RSGPaper RSGPaper.Prop34 in
theorem solution :
    (∀ {V : Type} [Finite V] (G : SimpleGraph V) (k : IndexKind), k ≠ IndexKind.vertex →
      ∀ (H : Subgroup (Equiv.Perm V)) (σ : IdxType G k → GraphAut G),
        H ≤ GraphAut G → IsSystem G k σ → Supports G k H σ →
          kClosure 4 H ≤ GraphAut G ∧ Supports G k (kClosure 4 H) σ ∧
            (witnessGroup G k σ = H → ∀ g ∈ kClosure 4 H, ∀ h ∈ H, g * h * g⁻¹ ∈ H)) ∧
    (∀ {V : Type} [Finite V] (G : SimpleGraph V) (k : IndexKind), k ≠ IndexKind.vertex →
      ∀ H : Subgroup (Equiv.Perm V),
        (H ≤ GraphAut G ∧ ∃ σ : IdxType G k → GraphAut G, IsSystem G k σ ∧ Supports G k H σ) →
        (∀ H' : Subgroup (Equiv.Perm V),
          (H' ≤ GraphAut G ∧
            ∃ σ : IdxType G k → GraphAut G, IsSystem G k σ ∧ Supports G k H' σ) →
          H ≤ H' → H' = H) →
        kClosure 4 H = H) ∧
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (H : Subgroup (Equiv.Perm V))
        (σ : IdxType G IndexKind.edge → GraphAut G),
      H ≤ GraphAut G ∧ IsSystem G IndexKind.edge σ ∧ Supports G IndexKind.edge H σ ∧
        ¬ ∃ τ : IdxType G IndexKind.edge → GraphAut G,
          IsSystem G IndexKind.edge τ ∧ Supports G IndexKind.edge (kClosure 3 H) τ) := by
  refine ⟨?_, ?_, RSGPaper.Prop34Sharp.sharp⟩
  · intro V _ G k hk H σ hH _ hS
    exact ⟨kClosure_le_aut G hH, supports_kClosure G hk hH hS, normal_of_witness G hk hH hS⟩
  · intro V _ G k hk H ⟨hH, σ, hσ, hS⟩ hmax
    exact hmax _ ⟨kClosure_le_aut G hH, σ, hσ, supports_kClosure G hk hH hS⟩ (le_kClosure 4 H)
