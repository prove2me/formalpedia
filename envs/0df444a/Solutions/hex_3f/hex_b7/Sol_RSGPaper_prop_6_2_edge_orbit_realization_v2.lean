-- Prove2me | solution 1 for RSGPaper.prop_6_2_edge_orbit_realization_v2
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-29T03:16:24.359178+00:00
-- url     : https://prove2.me/submissions/c7054eef-1439-4d18-8120-1d856dd43a4c

import Definitions.hex_c8.hex_d3.Def_rsg_paper_primitive
import Theorems.hex_f4.hex_37.Thm_RSGPaper_thm_3_2_supporting_subgroup_criterion
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel

open RSGRecognition

set_option autoImplicit false

namespace RSGPaper.Prop62

open RSGPaper

/-! ### Kei facts for the three forms -/

section Forms

variable {X : Type} (s : X → Equiv.Perm X)

/-- The facts about the vertex operation used by the edge-orbit criterion. -/
def KeiFacts : Prop :=
  (∀ x, s x x = x) ∧ (∀ x y, s x (s x y) = y) ∧ Function.Injective s

lemma kei_affine (h : FormAffine (fun x y => s x y)) : KeiFacts s := by
  obtain ⟨p, d, hp, hp2, -, e, he⟩ := h
  haveI : Fact p.Prime := ⟨hp⟩
  have he' : ∀ x y, e (s x y) = 2 • e x - e y := he
  refine ⟨fun x => e.injective ?_, fun x y => e.injective ?_, fun x y hxy => e.injective ?_⟩
  · rw [he', two_nsmul, add_sub_cancel_right]
  · rw [he', he', sub_sub_cancel]
  · have h2 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have : (p : ℕ) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h0)
      rcases (Nat.dvd_prime Nat.prime_two).mp this with h1 | h1
      · exact hp.one_lt.ne' h1
      · exact hp2 h1
    have hz := congrArg e (congrArg (fun g : Equiv.Perm X => g x) hxy)
    simp only [he', two_nsmul] at hz
    -- `e x + e x - e x = e y + e y - e x`
    rw [add_sub_cancel_right] at hz
    have h5 : e x + e x = e y + e y := by
      have := congrArg (· + e x) hz
      simp only [sub_add_cancel] at this
      exact this
    have h3 : (2 : ZMod p) • (e x - e y) = 0 := by
      rw [smul_sub, two_smul, two_smul, h5, sub_self]
    rcases smul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 h2
    · exact sub_eq_zero.mp h4

lemma center_trivial {T : Type} [Group T] (hT : IsNonabelianFiniteSimple T) :
    ∀ u : T, (∀ w : T, u * w = w * u) → u = 1 := by
  obtain ⟨-, hsimple, a, b, hab⟩ := hT
  intro u hu
  have hc : Subgroup.center T = ⊥ := by
    rcases hsimple.eq_bot_or_eq_top_of_normal (Subgroup.center T) inferInstance with h | h
    · exact h
    · exfalso
      apply hab
      have : b ∈ Subgroup.center T := by rw [h]; trivial
      exact Subgroup.mem_center_iff.mp this a
  have : u ∈ Subgroup.center T := Subgroup.mem_center_iff.mpr fun w => (hu w).symm
  rw [hc, Subgroup.mem_bot] at this
  exact this

lemma kei_core (h : FormCore (fun x y => s x y)) : KeiFacts s := by
  obtain ⟨T, _, hT, e, he⟩ := h
  have he' : ∀ x y, e (s x y) = e x * (e y)⁻¹ * e x := he
  refine ⟨fun x => e.injective ?_, fun x y => e.injective ?_, fun x y hxy => e.injective ?_⟩
  · rw [he']; group
  · rw [he', he']; group
  · set a := e x
    set b := e y
    have hw : ∀ w : T, a * w * a = b * w * b := by
      intro w
      have := congrArg e (congrArg (fun g : Equiv.Perm X => g (e.symm w⁻¹)) hxy)
      simp only [he', Equiv.apply_symm_apply, inv_inv] at this
      exact this
    have hu : ∀ w : T, (b⁻¹ * a) * w = w * (b⁻¹ * a) := by
      intro w
      have h1 := hw w
      have h0 := hw 1
      simp only [mul_one] at h0
      -- `a * a = b * b`, so `a⁻¹ = a * b⁻¹ * b⁻¹ * ...`; derive commutation
      calc b⁻¹ * a * w = b⁻¹ * (a * w * a) * a⁻¹ := by group
        _ = b⁻¹ * (b * w * b) * a⁻¹ := by rw [h1]
        _ = w * (b * a⁻¹) := by group
        _ = w * (b⁻¹ * a) := by
          congr 1
          calc b * a⁻¹ = b⁻¹ * (b * b) * a⁻¹ := by group
            _ = b⁻¹ * (a * a) * a⁻¹ := by rw [h0]
            _ = b⁻¹ * a := by group
    have := center_trivial hT _ hu
    calc a = b * (b⁻¹ * a) := by group
      _ = b := by rw [this, mul_one]

lemma kei_class (h : FormClass (fun x y => s x y)) : KeiFacts s := by
  obtain ⟨T, _, a, k, hT, ha1, ha2, -, e, he⟩ := h
  have haa : ∀ z : T, a (a z) = z := fun z => by
    have := congrArg (fun m : MulAut T => m z) ha2
    simpa [MulAut.mul_apply] using this
  -- representatives
  let rep : X → Fin k → T := fun x i => (e x i).out
  have hrep : ∀ x i, ((rep x i : T) : T ⧸ fixedSubgroup a) = e x i := fun x i => QuotientGroup.out_eq' _
  have hop : ∀ x y i, e (s x y) i = ((rep x i * a ((rep x i)⁻¹ * rep y i) : T) : T ⧸ fixedSubgroup a) :=
    fun x y => he x y (rep x) (rep y) (fun i => (hrep x i).symm) (fun i => (hrep y i).symm)
  refine ⟨?_, ?_, ?_⟩
  · intro x
    apply e.injective
    funext i
    rw [hop, inv_mul_cancel, map_one, mul_one, hrep]
  · intro x y
    apply e.injective
    funext i
    -- use the representative `t a(t⁻¹ u)` for `s x y`
    set t := rep x i
    set u := rep y i
    have h1 := he x (s x y) (rep x) (fun j => rep x j * a ((rep x j)⁻¹ * rep y j))
      (fun j => (hrep x j).symm) (fun j => hop x y j) i
    rw [h1]
    simp only [← mul_assoc, inv_mul_cancel, one_mul]
    rw [haa, ← mul_assoc, mul_inv_cancel, one_mul, hrep]
  · intro x y hxy
    apply e.injective
    funext i
    set t := rep x i
    set t' := rep y i
    -- for every `u`, `t a(t⁻¹ u)` and `t' a(t'⁻¹ u)` give the same coset
    have hcos : ∀ u : T, ((t * a (t⁻¹ * u) : T) : T ⧸ fixedSubgroup a) = ((t' * a (t'⁻¹ * u) : T) : T ⧸ fixedSubgroup a) := by
      intro u
      let z : X := e.symm (fun _ => (u : T ⧸ fixedSubgroup a))
      have hz : ∀ j, e z j = (u : T ⧸ fixedSubgroup a) := fun j => by simp [z]
      have h1 := he x z (rep x) (fun _ => u) (fun j => (hrep x j).symm) (fun j => hz j) i
      have h2 := he y z (rep y) (fun _ => u) (fun j => (hrep y j).symm) (fun j => hz j) i
      have h3 : e (s x z) i = e (s y z) i := by rw [hxy]
      rw [h1, h2] at h3
      exact h3
    set m := a t' * t'⁻¹ * t * (a t)⁻¹
    have hconj : ∀ v : T, v⁻¹ * m * v ∈ fixedSubgroup a := by
      intro v
      obtain ⟨u, rfl⟩ : ∃ u, a u = v := ⟨a v, haa v⟩
      have := QuotientGroup.eq.mp (hcos u).symm
      -- `(t' a(t'⁻¹u))⁻¹ (t a(t⁻¹u)) ∈ C`
      have hexp : (t' * a (t'⁻¹ * u))⁻¹ * (t * a (t⁻¹ * u)) = (a u)⁻¹ * m * a u := by
        simp only [m, map_mul, map_inv]
        group
      rw [hexp] at this
      exact this
    have hm : m = 1 := by
      have hN : Subgroup.normalClosure {m} ≤ fixedSubgroup a := by
        rw [Subgroup.normalClosure, Subgroup.closure_le]
        intro w hw
        obtain ⟨m', hm', hconjw⟩ := Group.mem_conjugatesOfSet_iff.mp hw
        rw [Set.mem_singleton_iff] at hm'
        subst hm'
        obtain ⟨c, rfl⟩ := isConj_iff.mp hconjw
        have := hconj c⁻¹
        rwa [inv_inv] at this
      rcases hT.2.1.eq_bot_or_eq_top_of_normal _ (Subgroup.normalClosure_normal) with hb | htop
      · have : m ∈ Subgroup.normalClosure {m} :=
          Subgroup.subset_normalClosure (Set.mem_singleton m)
        rw [hb, Subgroup.mem_bot] at this
        exact this
      · exfalso
        apply ha1
        ext z
        have : z ∈ fixedSubgroup a := hN (by rw [htop]; trivial)
        exact this
    have hfix : a (t'⁻¹ * t) = t'⁻¹ * t := by
      have h1 : t'⁻¹ * t = (a t')⁻¹ * a t := by
        calc t'⁻¹ * t = (a t')⁻¹ * m * a t := by simp only [m]; group
          _ = (a t')⁻¹ * a t := by rw [hm, mul_one]
      rw [map_mul, map_inv]
      exact h1.symm
    have hq : ((t' : T) : T ⧸ fixedSubgroup a) = (t : T ⧸ fixedSubgroup a) :=
      QuotientGroup.eq.mpr hfix
    rw [← hrep x i, ← hrep y i]
    exact hq.symm

lemma kei_facts (hQ : FormAffine (fun x y => s x y) ∨ FormCore (fun x y => s x y) ∨
    FormClass (fun x y => s x y)) : KeiFacts s := by
  rcases hQ with h | h | h
  · exact kei_affine s h
  · exact kei_core s h
  · exact kei_class s h

end Forms

/-! ### The general argument -/

section Main

variable {X : Type} [Finite X] {s : X → Equiv.Perm X} {J : Subgroup (Equiv.Perm X)}

lemma equivariant (hJA : ∀ g ∈ J, ∀ x y : X, g (s x y) = s (g x) (g y)) {g : Equiv.Perm X}
    (hg : g ∈ J) (y : X) : s (g y) = g * s y * g⁻¹ := by
  apply Equiv.ext
  intro z
  have := hJA g hg y (g⁻¹ z)
  rw [show g (g⁻¹ z) = z from g.apply_symm_apply z] at this
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← this]

lemma label_sq (hK : KeiFacts s) (x : X) : s x * s x = 1 :=
  Equiv.ext fun y => hK.2.1 x y

lemma label_mem (hK : KeiFacts s) {o : X} (hNJ : displacementGroup s ≤ J) (hoJ : s o ∈ J)
    (x : X) : s x ∈ J := by
  have hxo : s x * s o ∈ J := hNJ (Subgroup.subset_closure ⟨(x, o), rfl⟩)
  have : s x = s x * s o * s o := by rw [mul_assoc, label_sq hK, mul_one]
  rw [this]
  exact J.mul_mem hxo hoJ

/-- On an edge, `[s_x, s_y] ≠ 1` iff `s_x` moves `y`. -/
lemma moves_iff (hK : KeiFacts s) (hJA : ∀ g ∈ J, ∀ x y : X, g (s x y) = s (g x) (g y))
    {o : X} (hNJ : displacementGroup s ≤ J) (hoJ : s o ∈ J) (x y : X) :
    s x y = y ↔ s x * s y = s y * s x := by
  have he := equivariant hJA (label_mem hK hNJ hoJ x) y
  constructor
  · intro h
    rw [h] at he
    calc s x * s y = s x * s y * (s x)⁻¹ * s x := by group
      _ = s y * s x := by rw [← he]
  · intro h
    apply hK.2.2
    rw [he, h, mul_assoc, mul_inv_cancel, mul_one]

lemma edge_rep {G : SimpleGraph X} (e : G.edgeSet) :
    ∃ (x y : X) (h : G.Adj x y), e = ⟨s(x, y), G.mem_edgeSet.mpr h⟩ := by
  obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep e.val
  have h : G.Adj x y := by
    have := e.property
    rw [← hxy] at this
    exact this
  exact ⟨x, y, h, Subtype.ext hxy.symm⟩

lemma edgeImage_mk {G : SimpleGraph X} (f : GraphAut G) {x y : X} (h : G.Adj x y)
    (h' : G.Adj (f.val x) (f.val y)) :
    edgeImage G f ⟨s(x, y), G.mem_edgeSet.mpr h⟩ = ⟨s(f.val x, f.val y), G.mem_edgeSet.mpr h'⟩ := by
  apply Subtype.ext
  change Sym2.map f.val s(x, y) = s(f.val x, f.val y)
  rw [Sym2.map_mk]

end Main

end RSGPaper.Prop62

open RSGPaper RSGPaper.Prop62 in
theorem solution {X : Type} [Finite X] (s : X → Equiv.Perm X)
    (hQ : FormAffine (fun x y => s x y) ∨ FormCore (fun x y => s x y) ∨
      FormClass (fun x y => s x y))
    (o : X) (J : Subgroup (Equiv.Perm X)) (hNJ : displacementGroup s ≤ J) (hoJ : s o ∈ J)
    (hJA : ∀ g ∈ J, ∀ x y : X, g (s x y) = s (g x) (g y))
    (hprim : MulAction.IsPreprimitive J X)
    (G : SimpleGraph X) (hedge : G.edgeSet.Nonempty) (τ : G.edgeSet → Equiv.Perm X) :
    (∃ σ : Index G → GraphAut G, (∀ x, (σ (.inl x)).val = s x) ∧
        (∀ e, (σ (.inr e)).val = τ e) ∧
        IsSystem G IndexKind.full σ ∧ witnessGroup G IndexKind.full σ = J) ↔
      (G.edgeSet.Nonempty ∧
        (∀ g ∈ J, ∀ x y : X, G.Adj x y → G.Adj (g x) (g y)) ∧
        (∀ (x y : X) (h : G.Adj x y),
          s x * s y ≠ s y * s x ∧
          τ ⟨s(x, y), G.mem_edgeSet.mpr h⟩ ∈ J ∧
          τ ⟨s(x, y), G.mem_edgeSet.mpr h⟩ * τ ⟨s(x, y), G.mem_edgeSet.mpr h⟩ = 1 ∧
          τ ⟨s(x, y), G.mem_edgeSet.mpr h⟩ x = y ∧ τ ⟨s(x, y), G.mem_edgeSet.mpr h⟩ y = x ∧
          ∀ g ∈ J, g x = x → g y = y →
            τ ⟨s(x, y), G.mem_edgeSet.mpr h⟩ * g = g * τ ⟨s(x, y), G.mem_edgeSet.mpr h⟩) ∧
        (∀ g ∈ J, ∀ (x y : X) (h : G.Adj x y) (h' : G.Adj (g x) (g y)),
          τ ⟨s(g x, g y), G.mem_edgeSet.mpr h'⟩ = g * τ ⟨s(x, y), G.mem_edgeSet.mpr h⟩ * g⁻¹) ∧
        displacementGroup s ⊔ Subgroup.closure (insert (s o) (Set.range τ)) = J) := by
  have hK := kei_facts s hQ
  have hsJ := label_mem hK hNJ hoJ
  -- the witness group of a system with these labels
  have hrange : ∀ σ : Index G → GraphAut G, (∀ x, (σ (.inl x)).val = s x) →
      (∀ e, (σ (.inr e)).val = τ e) →
      witnessGroup G IndexKind.full σ = Subgroup.closure (Set.range s ∪ Set.range τ) := by
    intro σ h1 h2
    unfold witnessGroup
    congr 1
    ext g
    constructor
    · rintro ⟨(x | e), rfl⟩
      · exact Or.inl ⟨x, (h1 x).symm⟩
      · exact Or.inr ⟨e, (h2 e).symm⟩
    · rintro (⟨x, rfl⟩ | ⟨e, rfl⟩)
      · exact ⟨.inl x, h1 x⟩
      · exact ⟨.inr e, h2 e⟩
  -- generation in the two forms
  have hgen : ∀ (_ : ∀ e, τ e ∈ J),
      Subgroup.closure (Set.range s ∪ Set.range τ) =
        displacementGroup s ⊔ Subgroup.closure (insert (s o) (Set.range τ)) := by
    intro hτJ
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro _ (⟨x, rfl⟩ | ⟨e, rfl⟩)
      · have : s x = s x * s o * s o := by rw [mul_assoc, label_sq hK, mul_one]
        rw [this]
        exact Subgroup.mul_mem _
          (Subgroup.mem_sup_left (Subgroup.subset_closure ⟨(x, o), rfl⟩))
          (Subgroup.mem_sup_right (Subgroup.subset_closure (Set.mem_insert _ _)))
      · exact Subgroup.mem_sup_right (Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨e, rfl⟩))
    · apply sup_le
      · rw [displacementGroup, Subgroup.closure_le]
        rintro _ ⟨⟨x, y⟩, rfl⟩
        exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl ⟨x, rfl⟩))
          (Subgroup.subset_closure (Or.inl ⟨y, rfl⟩))
      · apply Subgroup.closure_mono
        rintro _ (rfl | ⟨e, rfl⟩)
        · exact Or.inl ⟨o, rfl⟩
        · exact Or.inr ⟨e, rfl⟩
  constructor
  · rintro ⟨σ, h1, h2, hσ, hW⟩
    have hW' := hrange σ h1 h2
    have hWaut : witnessGroup G IndexKind.full σ ≤ GraphAut G :=
      (Subgroup.closure_le _).mpr (by rintro _ ⟨a, rfl⟩; exact (σ a).property)
    have hJaut : ∀ g ∈ J, g ∈ GraphAut G := fun g hg => hWaut (hW ▸ hg)
    have hsupp := (thm_3_2_supporting_subgroup_criterion G IndexKind.full).2.1 σ hσ
    have hτJ : ∀ e, τ e ∈ J := fun e => by
      rw [← hW, ← h2 e]
      exact Subgroup.subset_closure ⟨.inr e, rfl⟩
    -- equivariance of edge labels under `J`
    have htrans : ∀ g (hg : g ∈ J) (x y : X) (h : G.Adj x y) (h' : G.Adj (g x) (g y)),
        τ ⟨s(g x, g y), G.mem_edgeSet.mpr h'⟩ = g * τ ⟨s(x, y), G.mem_edgeSet.mpr h⟩ * g⁻¹ := by
      intro g hg x y h h'
      let g' : GraphAut G := ⟨g, hJaut g hg⟩
      have hS := hsupp.2 g' (hW ▸ hg) (.inr ⟨s(x, y), G.mem_edgeSet.mpr h⟩)
      change σ (.inr (edgeImage G g' ⟨s(x, y), G.mem_edgeSet.mpr h⟩)) = _ at hS
      rw [edgeImage_mk g' h h'] at hS
      have := congrArg Subtype.val hS
      rw [h2, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, h2] at this
      exact this
    refine ⟨hedge, fun g hg x y hxy => (hJaut g hg x y).mpr hxy, ?_, htrans, ?_⟩
    · intro x y hxy
      let e : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr hxy⟩
      have hv : ValidAt G (.inr e) (σ (.inr e)) := hσ.1 (.inr e)
      have hvx : ValidAt G (.inl x) (σ (.inl x)) := hσ.1 (.inl x)
      have hsq := congrArg Subtype.val hv.1
      rw [Subgroup.coe_mul, h2] at hsq
      have hsw := hv.2.2 x y rfl
      rw [h2] at hsw
      refine ⟨?_, hτJ e, hsq, hsw.1, hsw.2, ?_⟩
      · intro hc
        apply hvx.2.2.2 y hxy
        rw [h1]
        exact (moves_iff hK hJA hNJ hoJ x y).mpr hc
      · intro g hg hgx hgy
        have h' : G.Adj (g x) (g y) := by rw [hgx, hgy]; exact hxy
        have := htrans g hg x y hxy h'
        simp only [hgx, hgy] at this
        calc τ e * g = g * τ e * g⁻¹ * g := by
              conv_lhs => rw [show τ e = τ ⟨s(x, y), G.mem_edgeSet.mpr hxy⟩ from rfl, this]
          _ = g * τ e := by group
    · rw [← hgen hτJ, ← hW', hW]
  · rintro ⟨-, hadj, hedgeC, htr, hgenJ⟩
    have hτJ : ∀ e, τ e ∈ J := by
      intro e
      obtain ⟨x, y, hxy, rfl⟩ := edge_rep e
      exact (hedgeC x y hxy).2.1
    have hJaut : ∀ g ∈ J, g ∈ GraphAut G := by
      intro g hg u v
      constructor
      · intro h
        have := hadj g⁻¹ (J.inv_mem hg) _ _ h
        simpa using this
      · exact hadj g hg u v
    haveI : MulAction.IsPreprimitive J X := hprim
    -- every vertex has a neighbour
    have hnb : ∀ x, ∃ w, G.Adj x w := by
      intro x
      obtain ⟨e, he⟩ := hedge
      induction e using Sym2.ind with
      | h u v =>
        obtain ⟨g, hg⟩ := MulAction.exists_smul_eq J u x
        refine ⟨g.val v, ?_⟩
        have : G.Adj (g.val u) (g.val v) := hadj g.val g.property u v he
        rwa [show g.val u = x from hg] at this
    let σ0 : Index G → GraphAut G
      | .inl x => ⟨s x, hJaut _ (hsJ x)⟩
      | .inr e => ⟨τ e, hJaut _ (hτJ e)⟩
    have hmove : ∀ x w, G.Adj x w → s x w ≠ w := fun x w hw heq =>
      (hedgeC x w hw).1 ((moves_iff hK hJA hNJ hoJ x w).mp heq)
    refine ⟨σ0, fun _ => rfl, fun _ => rfl, ⟨?_, ?_⟩, ?_⟩
    · rintro (x | e)
      · refine ⟨Subtype.ext (label_sq hK x), fun h1 => ?_, hK.1 x, hmove x⟩
        obtain ⟨w, hw⟩ := hnb x
        apply hmove x w hw
        have := congrArg (fun f : GraphAut G => f.val w) h1
        exact this
      · obtain ⟨x, y, hxy, rfl⟩ := edge_rep e
        obtain ⟨-, -, hsq, hx, hy, -⟩ := hedgeC x y hxy
        refine ⟨Subtype.ext hsq, fun h1 => ?_, ?_⟩
        · have := congrArg (fun f : GraphAut G => f.val x) h1
          change τ _ x = x at this
          rw [hx] at this
          exact G.ne_of_adj hxy this.symm
        · intro u v huv
          rw [Sym2.eq_iff] at huv
          rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hx, hy⟩
          · exact ⟨hy, hx⟩
    · rintro (x | e) (y | f)
      · apply Subtype.ext
        show s (s x y) * s x = s x * s y
        rw [equivariant hJA (hsJ x) y]
        group
      · obtain ⟨u, v, huv, rfl⟩ := edge_rep f
        apply Subtype.ext
        have h' : G.Adj (s x u) (s x v) := hadj _ (hsJ x) u v huv
        show τ (edgeImage G (σ0 (.inl x)) ⟨s(u, v), G.mem_edgeSet.mpr huv⟩) * s x =
          s x * τ ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
        rw [edgeImage_mk (σ0 (.inl x)) huv h']
        show τ ⟨s(s x u, s x v), _⟩ * s x = _
        rw [htr (s x) (hsJ x) u v huv h']
        group
      · apply Subtype.ext
        show s (τ e y) * τ e = τ e * s y
        rw [equivariant hJA (hτJ e) y]
        group
      · obtain ⟨u, v, huv, rfl⟩ := edge_rep f
        apply Subtype.ext
        have h' : G.Adj (τ e u) (τ e v) := hadj _ (hτJ e) u v huv
        show τ (edgeImage G (σ0 (.inr e)) ⟨s(u, v), G.mem_edgeSet.mpr huv⟩) * τ e =
          τ e * τ ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
        rw [edgeImage_mk (σ0 (.inr e)) huv h']
        show τ ⟨s(τ e u, τ e v), _⟩ * τ e = _
        rw [htr (τ e) (hτJ e) u v huv h']
        group
    · rw [hrange σ0 (fun _ => rfl) (fun _ => rfl), hgen hτJ, hgenJ]
