-- Prove2me | Definitions.hex_2a.hex_0d.Def_SQChunk042
-- name    : SQChunk042
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:49:19.457689+00:00
-- url     : https://prove2.me/theorems/2a0d2502-7b91-54f8-97b4-0b864bbba371
-- title:
--   SQChunk042
-- statement:
--   SQChunk042 following staged handoff handoffs/squareexp/chunk_42.lean (cont-5 240b4fc5 owns). Imports Def_SQChunk040 at L7; metadata depends_on_chunks [2,10,11,13,18,34,40]; sandbox build OK wall 46.8s.
-- source:
--   Local v4.33.1 port; see /work/problems/scout/solve/handoffs/squareexp/chunk_42.lean (gate run127).

import Definitions.hex_62.hex_98.Def_SQChunk002
import Definitions.hex_30.hex_5d.Def_SQChunk010
import Definitions.hex_89.hex_ed.Def_SQChunk011
import Definitions.hex_c7.hex_c8.Def_SQChunk013
import Definitions.hex_58.hex_bb.Def_SQChunk018
import Definitions.hex_1c.hex_60.Def_SQChunk034
import Definitions.hex_cf.hex_6c.Def_SQChunk040
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Packing.Projection -/
/-!
# Placing bundles on permutation layers

A layer is a permutation of the terminals. To complete a matching we
allow a zero demand between a slack row and a slack column. Hall's
condition follows by counting either saturated rows or saturated columns.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

variable {X : Type} [Fintype X]

private theorem saturated (a : X → X → ℕ) (n : ℕ) (hn : 0 < n)
    (cols : ∀ j, ∑ i, a i j ≤ n) (s t : Finset X)
    (full : ∀ i ∈ s, ∑ j, a i j = n)
    (supp : ∀ i ∈ s, ∀ j ∉ t, a i j = 0) : s.card ≤ t.card := by
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    s.card * n = ∑ i ∈ s, ∑ j ∈ t, a i j := by
      rw [← Nat.nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun i hi =>
        ((sum_subset (subset_univ t) (fun j _ hj => supp i hi j hj)).trans (full i hi)).symm
    _ ≤ ∑ j ∈ t, n := by
      rw [sum_comm]
      exact sum_le_sum fun j _ => (sum_le_sum_of_subset (subset_univ s)).trans (cols j)
    _ = t.card * n := by simp

private theorem match_full (a : X → X → ℕ) (n : ℕ) (hn : 0 < n)
    (rows : ∀ i, ∑ j, a i j ≤ n) (cols : ∀ j, ∑ i, a i j ≤ n) :
    ∃ σ : Equiv.Perm X, ∀ i,
      0 < a i (σ i) ∨ (∑ j, a i j) < n ∧ (∑ k, a k (σ i)) < n := by
  let f (i : X) := univ.filter fun j => 0 < a i j ∨ (∑ k, a i k) < n ∧ (∑ k, a k j) < n
  have hall (s : Finset X) : s.card ≤ (s.biUnion f).card := by
    let t := s.biUnion f
    have no_edge i (hi : i ∈ s) j (hj : j ∉ t) :
        a i j = 0 ∧ ((∑ k, a i k) < n → (∑ k, a k j) = n) := by
      have h : j ∉ f i := fun e => hj (mem_biUnion.mpr ⟨i, hi, e⟩)
      simp only [f, mem_filter, mem_univ, true_and] at h
      have := cols j
      omega
    change s.card ≤ t.card
    by_cases full : ∀ i ∈ s, ∑ j, a i j = n
    · exact saturated a n hn cols s t full (fun i hi j hj => (no_edge i hi j hj).1)
    · push Not at full
      obtain ⟨i, hi, hdef⟩ := full
      have hb := saturated (fun j k => a k j) n hn rows tᶜ sᶜ
        (fun j hj => (no_edge i hi j (mem_compl.mp hj)).2 (lt_of_le_of_ne (rows i) hdef))
        (fun j hj k hk => (no_edge k (by simpa using hk) j (mem_compl.mp hj)).1)
      rw [card_compl, card_compl] at hb
      have := card_le_univ s
      have := card_le_univ t
      omega
  obtain ⟨g, hg, hs⟩ := (all_card_le_biUnion_card_iff_existsInjective' f).mp hall
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg),
    fun i => (mem_filter.mp (hs i)).2⟩

/-- A nonnegative integral demand matrix with row and column sums at most
`n` is dominated entrywise by a sum of `n` permutation matrices. -/
theorem permutation_layers (a : X → X → ℕ) (n : ℕ)
    (rows : ∀ i, ∑ j, a i j ≤ n) (cols : ∀ j, ∑ i, a i j ≤ n) :
    ∃ σ : Fin n → Equiv.Perm X, ∀ i j, a i j ≤ ∑ t, if σ t i = j then 1 else 0 := by
  induction n generalizing a with
  | zero =>
    refine ⟨Fin.elim0, fun i j => ?_⟩
    have h := (single_le_sum (fun k _ => Nat.zero_le (a i k)) (mem_univ j)).trans (rows i)
    exact h.trans (Nat.zero_le _)
  | succ n ih =>
    obtain ⟨τ, hτ⟩ := match_full a (n + 1) (by omega) rows cols
    let b (i j : X) := a i j - if τ i = j then 1 else 0
    have cut (f g : X → ℕ) (x : X) (cap : ∑ i, f i ≤ n + 1)
        (hfg : ∀ i, g i ≤ f i) (dec : g x = f x - 1)
        (tight : 0 < f x ∨ ∑ i, f i < n + 1) : (∑ i, g i) ≤ n := by
      rcases tight with hx | hs
      · have := sum_lt_sum (fun i (_ : i ∈ univ) => hfg i)
          ⟨x, mem_univ x, by omega⟩
        omega
      · exact (sum_le_sum (fun i _ => hfg i)).trans (Nat.le_of_lt_succ hs)
    have hr i : ∑ j, b i j ≤ n :=
      cut (a i) (b i) (τ i) (rows i) (fun _ => Nat.sub_le _ _) (by simp [b])
        ((hτ i).imp_right And.left)
    have hc j : ∑ i, b i j ≤ n := by
      refine cut (fun i => a i j) (fun i => b i j) (τ.symm j) (cols j)
        (fun _ => Nat.sub_le _ _) (by simp [b]) ?_
      simpa only [Equiv.apply_symm_apply] using (hτ (τ.symm j)).imp_right And.right
    obtain ⟨σ, hσ⟩ := ih b hr hc
    refine ⟨Fin.cons τ σ, ?_⟩
    intro i j
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hi := hσ i j
    unfold b at hi
    omega

/-- Place each requested unit on a layer and port carrying its ordered
pair of terminals. Different pairs cannot collide at a terminal, since
each layer routes a permutation. -/
theorem rotor_placement (a : X → X → ℕ) (U w : ℕ) (hw : 0 < w)
    (rows : ∀ i, ∑ j, a i j ≤ U) (cols : ∀ j, ∑ i, a i j ≤ U) :
    ∃ σ : Fin (U / w + Fintype.card X) → Equiv.Perm X, ∀ i j,
      Nonempty (Fin (a i j) ↪ {t // σ t i = j} × Fin w) := by
  have round (f : X → ℕ) (hf : ∑ i, f i ≤ U) :
      (∑ i, (f i / w + 1)) ≤ U / w + Fintype.card X := by
    rw [sum_add_distrib, sum_const, card_univ, Nat.nsmul_eq_mul, mul_one]
    apply Nat.add_le_add_right
    rw [Nat.le_div_iff_mul_le hw, sum_mul]
    exact (sum_le_sum (fun i _ => Nat.div_mul_le_self (f i) w)).trans hf
  obtain ⟨σ, hs⟩ := permutation_layers (fun i j => a i j / w + 1) _
    (fun i => round _ (rows i)) (fun j => round _ (cols j))
  refine ⟨σ, fun i j => Function.Embedding.nonempty_of_card_le ?_⟩
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype]
  calc
    _ ≤ (a i j / w + 1) * w := by
      rw [add_mul, one_mul]
      exact (Nat.lt_div_mul_add hw).le
    _ ≤ _ := Nat.mul_le_mul_right _ (by simpa only [sum_boole, Nat.cast_id] using hs i j)

/-- Capacity in scalar bits, with `Y` terminals, unit size `u` and
budget `b = F B`. The rounding overhead costs at most one budget. -/
theorem rotor_cost (U Y w : ℕ) (u b : ℝ) (hu : 0 ≤ u)
    (hU : (U : ℝ) * Y * u ≤ 9 * b) (hw : (Y : ℝ) ^ 2 * w * u ≤ b) :
    ((U / w + Y : ℕ) : ℝ) * Y * w * u ≤ 10 * b := by
  have hr : ((U / w : ℕ) : ℝ) * w ≤ U := by exact_mod_cast Nat.div_mul_le_self U w
  have hprod := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg Y)) hu
  rw [Nat.cast_add]
  linarith

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-! # Common support after relocating the ends of a contact -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

variable {X : Type} (N : X → Finset X)

def cube (p : X) : Finset X :=
  (N p).biUnion fun q => (N q).biUnion N

theorem mem_cube (p q : X) :
    q ∈ cube N p ↔ ∃ x ∈ N p, ∃ y ∈ N x, q ∈ N y := by
  simp only [cube, mem_biUnion]

theorem cube_symm (sym : ∀ x y, y ∈ N x → x ∈ N y) (p q : X) (hq : q ∈ cube N p) :
    p ∈ cube N q := by
  obtain ⟨x, hx, y, hy, hz⟩ := (mem_cube _ _ _).mp hq
  exact (mem_cube _ _ _).mpr ⟨y, sym _ _ hz, x, sym _ _ hy, sym _ _ hx⟩

theorem cube_mono {C : X → Finset X} (sub : ∀ x, C x ⊆ N x) (p : X) :
    cube C p ⊆ cube N p := by
  intro q hq
  obtain ⟨x, hx, y, hy, hz⟩ := (mem_cube _ _ _).mp hq
  exact (mem_cube _ _ _).mpr ⟨x, sub _ hx, y, sub _ hy, sub _ hz⟩

theorem cube_card {D : ℕ} (bound : ∀ p, (N p).card ≤ D) (p : X) :
    (cube N p).card ≤ D ^ 3 := by
  have step (T : X → Finset X) (L : ℕ) (ht : ∀ p, (T p).card ≤ L) (p : X) :
      ((N p).biUnion T).card ≤ D * L := calc
    _ ≤ ∑ x ∈ N p, (T x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ N p, L := sum_le_sum fun x _ => ht x
    _ ≤ D * L := by simpa using Nat.mul_le_mul_right L (bound p)
  simpa [cube, pow_succ, mul_assoc] using step _ _ (step N D bound) p

namespace Grouping
variable {V E : Type} [Fintype V] {N C : V → Finset V} {Δ D h k : ℕ}
  {B : ℝ} {l : V → Cell h → ℝ} (g : Grouping N C Δ D k B l)
  {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)
  (cs : ∀ v w, w ∈ C v → v ∈ C w) (sub : ∀ v, C v ⊆ N v)
  (hedge : ∀ e, dst e ∈ C (src e))

include cs sub hedge

theorem contact_core (col : Bool) {v w : V} (hw : w ∈ C v) (x : Cell h) :
    g.route m col w x ∈ cube (near C Δ) (g.route m col v x) :=
  (mem_cube _ _ _).mpr ⟨_, near_symm cs _ _ _ (g.route_near m cs sub hedge col v x),
    _, g.here_core cs sub hw x, g.route_near m cs sub hedge col w x⟩

theorem contact_full (ns : ∀ v w, w ∈ N v → v ∈ N w) (le : Δ ≤ D)
    (col : Bool) {v w : V} (hw : w ∈ N v) (x : Cell h) :
    g.route m col w x ∈ cube (near N D) (g.route m col v x) :=
  (mem_cube _ _ _).mpr
    ⟨_, near_mono sub le _ (near_symm cs _ _ _ (g.route_near m cs sub hedge col v x)),
     _, g.here_full ns le hw x, near_mono sub le _ (g.route_near m cs sub hedge col w x)⟩

end Grouping
end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-! # Placing the six parties of each matched pair on the contracted host -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Grouping

open Spectral.Tensor

variable {V E : Type} [Fintype V] {N C : V → Finset V} {Δ D h k : ℕ}
  {B : ℝ} {l : V → Cell h → ℝ} (g : Grouping N C Δ D k B l)
  {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)

/-- The last two parties charge their incidences to the indicated old endpoint. -/
def rep (col : Bool) (e : m.items) : Fin 6 → V × Cell h :=
  let a := (src (m.mate e), ix (m.mate e))
  let b := (dst (m.mate e), ix (m.mate e))
  let c := (src e.val, ix e.val)
  let d := (dst e.val, ix e.val)
  ![a, b, c, d, if col then d else a, if col then b else d]

def party (col : Bool) (e : m.items) (i : Fin 6) : Site V h :=
  g.route m col (g.rep m col e i).1 (g.rep m col e i).2

private theorem join_source (col : Bool) (e : m.items) :
    g.party m col e 2 = if col then g.party m col e 1 else g.party m col e 0 := by
  have hx := (m.spec e).1
  change g.route m col (src e.val) (ix e.val) =
    if col then g.route m col (dst (m.mate e)) (ix (m.mate e))
    else g.route m col (src (m.mate e)) (ix (m.mate e))
  rw [g.route_thin, g.route_thick m _ _ _ hx, g.route_thick m _ _ _ hx]

/-- Each profile class is internal on its designated side. -/
theorem party_closed (e : m.items) (t : Fin 8) :
    let c := decide (4 ≤ t.val)
    g.party m c e (sixPair t).1 = g.party m c e (sixPair t).2 := by
  have r : g.party m false e 2 = g.party m false e 0 := g.join_source m false e
  have c : g.party m true e 2 = g.party m true e 1 := g.join_source m true e
  fin_cases t
  · exact r.symm
  · rfl
  · exact r
  · rfl
  · exact c.symm
  · rfl
  · exact c
  · rfl

/-- Every replacement wire is internal in at least one layout. -/
theorem party_internal (e : m.items) (t : Fin 8) :
    g.party m false e (sixPair t).1 = g.party m false e (sixPair t).2 ∨
    g.party m true e (sixPair t).1 = g.party m true e (sixPair t).2 := by
  have h := g.party_closed m e t
  cases hc : decide (4 ≤ t.val)
  · exact .inl (hc ▸ h)
  · exact .inr (hc ▸ h)

/-- All six parties lie among three sites on a path of length at most three. -/
theorem party_near (cs : ∀ v w, w ∈ C v → v ∈ C w) (sub : ∀ v, C v ⊆ N v)
    (hedge : ∀ e, dst e ∈ C (src e)) (col : Bool) (e : m.items) (i j : Fin 6) :
    g.party m col e j ∈ cube (near C Δ) (g.party m col e i) := by
  let a := g.here (src (m.mate e)) (ix (m.mate e))
  let b := g.here (dst (m.mate e)) (ix (m.mate e))
  let d := g.here (dst e.val) (ix e.val)
  let y := g.route m col (dst e.val) (ix e.val)
  have ab : b ∈ near C Δ a := g.here_core cs sub (hedge _) _
  have ad : d ∈ near C Δ a := by
    have ha : a = g.here (src e.val) (ix e.val) := congrArg g.site (m.spec e).2.1
    rw [ha]
    exact g.here_core cs sub (hedge _) _
  have dy : y ∈ near C Δ d := g.route_near m cs sub hedge _ _ _
  have anchor (i : Fin 6) : ∃ z, (z = a ∨ z = d) ∧ g.party m col e i ∈ near C Δ z := by
    have h₀ : g.party m col e 0 ∈ near C Δ a := by
      change g.route m col _ (ix (m.mate e)) ∈ _
      rw [g.route_thick m _ _ _ (m.spec e).1]
      exact near_self _ _ _
    have h₁ : g.party m col e 1 ∈ near C Δ a := by
      change g.route m col _ (ix (m.mate e)) ∈ _
      rw [g.route_thick m _ _ _ (m.spec e).1]
      exact ab
    have h₂ : g.party m col e 2 ∈ near C Δ a := by
      rw [g.join_source]; split_ifs <;> assumption
    have h₃ : g.party m col e 3 ∈ near C Δ d := dy
    fin_cases i
    · exact ⟨a, .inl rfl, h₀⟩
    · exact ⟨a, .inl rfl, h₁⟩
    · exact ⟨a, .inl rfl, h₂⟩
    · exact ⟨d, .inr rfl, h₃⟩
    · cases col
      · exact ⟨a, .inl rfl, h₀⟩
      · exact ⟨d, .inr rfl, h₃⟩
    · cases col
      · exact ⟨d, .inr rfl, h₃⟩
      · exact ⟨a, .inl rfl, h₁⟩
  obtain ⟨x, hx, hi⟩ := anchor i
  obtain ⟨z, hz, hj⟩ := anchor j
  refine (mem_cube _ _ _).mpr ⟨x, near_symm cs _ _ _ hi, z, ?_, hj⟩
  rcases hx with rfl | rfl <;> rcases hz with rfl | rfl
  · exact near_self _ _ _
  · exact ad
  · exact near_symm cs _ _ _ ad
  · exact near_self _ _ _

end OAI.LinearAlgebra.MatrixExponent.Packing.Grouping
end

/-! # Splitting the original unit wires into matched pairs and untouched wires -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset Spectral.Tensor
open scoped Classical

variable {V E P : Type} {h : ℕ} {ix : E → Cell h}

namespace Matching
variable {src dst : E → P} (m : Matching src dst ix)

def pairEdge : m.items × Fin 2 ↪ E where
  toFun p := if p.2 = 0 then m.mate p.1 else p.1.val
  inj' := by
    rintro ⟨x, i⟩ ⟨y, j⟩ he
    have disjoint (a b : m.items) : m.mate a ≠ b.val := fun h =>
      m.thin _ _ b.property (h ▸ (m.spec a).1)
    fin_cases i <;> fin_cases j
    · exact Prod.ext (m.mate.injective he) rfl
    · exact (disjoint _ _ he).elim
    · exact (disjoint _ _ he.symm).elim
    · exact Prod.ext (Subtype.ext he) rfl

abbrev unpaired := {e // e ∉ Set.range m.pairEdge}

def partition [Fintype E] : (m.items × Fin 2) ⊕ m.unpaired ≃ E :=
  (m.pairEdge.toEquivRange.sumCongr (.refl _)).trans (Equiv.Set.sumCompl _)

abbrev replaced (b : ℕ) (f : m.items → Fin 8 → ℕ) :=
  (Σ e : m.items, Σ j : Fin 8, Fin (f e j)) ⊕ (m.unpaired × Fin b)

variable [Fintype E]

theorem card_items : Fintype.card m.items = m.count := Fintype.card_subtype _

theorem card_partition : 2 * m.count + Fintype.card m.unpaired = Fintype.card E := by
  simpa [Fintype.card_sum, Fintype.card_prod, m.card_items, Nat.mul_comm] using
    Fintype.card_congr m.partition

end Matching

namespace Grouping

variable [Fintype V] {N C : V → Finset V} {Δ D k : ℕ}
  {B : ℝ} {l : V → Cell h → ℝ} (g : Grouping N C Δ D k B l)
  {src dst : E → V} (m : Matching (g.ends src ix) (g.ends dst ix) ix)

theorem rep_demand (col : Bool) (e : m.items) (j : Fin 2) :
    Prod.map (g.rep m col e) (g.rep m col e) (sixDemandPair j) =
      ((src (m.pairEdge (e, j)), ix (m.pairEdge (e, j))),
       (dst (m.pairEdge (e, j)), ix (m.pairEdge (e, j)))) := by
  fin_cases j <;> rfl

variable {b : ℕ} {f : m.items → Fin 8 → ℕ}

/-- Endpoints before removing loops. A replacement edge has width
one `b`-th of an original unit. -/
def contact (col : Bool) : m.replaced b f → Site V h × Site V h
  | .inl ⟨e, j, _⟩ => Prod.map (g.party m col e) (g.party m col e) (sixPair j)
  | .inr (e, _) => (g.route m col (src e.val) (ix e.val), g.route m col (dst e.val) (ix e.val))

theorem contact_mem (cs : ∀ v w, w ∈ C v → v ∈ C w) (sub : ∀ v, C v ⊆ N v)
    (hedge : ∀ e, dst e ∈ C (src e)) (col : Bool) (s : m.replaced b f) :
    (g.contact m col s).2 ∈ cube (near C Δ) (g.contact m col s).1 := by
  rcases s with ⟨e, j, t⟩ | ⟨e, t⟩
  · exact g.party_near m cs sub hedge col e _ _
  · exact g.contact_core m cs sub hedge col (hedge _) _

end Grouping
end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-! # Treating a group index as an extra host coordinate -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

variable {V : Type} {h : ℕ}

def inGroup (a : ℕ) (N : V → Finset V) (p : V × Cell a) := N p.1 ×ˢ {p.2}

@[simp] theorem mem_inGroup (a : ℕ) (N : V → Finset V) (p q : V × Cell a) :
    q ∈ inGroup a N p ↔ q.1 ∈ N p.1 ∧ q.2 = p.2 := by simp only [inGroup, mem_product, mem_singleton]

def splitCell (a : ℕ) (ha : a ≤ h) : Cell h ≃ Cell a × Cell (h - a) :=
  Equiv.ofBijective (fun x => (ancestor ha x, suffix a x)) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, by rw [Fintype.card_prod, card_cell, card_cell, card_cell, ← pow_add,
      Nat.add_sub_of_le ha]⟩
    intro x y e
    obtain ⟨hp, hs⟩ := Prod.mk.inj e
    funext i
    by_cases hi : i.val < a
    · exact congrFun hp ⟨i, hi⟩
    · have he := congrFun hs ⟨i.val - a, by have := i.isLt; omega⟩
      simpa [suffix, Nat.add_sub_of_le (Nat.le_of_not_gt hi)] using he)

def splitAddr (V : Type) (a : ℕ) (ha : a ≤ h) :
    V × Cell h ≃ (V × Cell a) × Cell (h - a) :=
  ((Equiv.refl V).prodCongr (splitCell a ha)).trans (Equiv.prodAssoc _ _ _).symm

namespace HostNet

variable {F T : Type} {x y : Wire} {u : ℕ} {L : Fringe x y T}
  (G : HostNet F L h u) (a : ℕ) (ha : a ≤ h)

def regroup : HostNet F L (h - a) u where
  diagram := G.diagram
  V := G.V × Cell a
  E := G.E
  src e := (G.src e, ancestor ha (G.ix e))
  dst e := (G.dst e, ancestor ha (G.ix e))
  ix e := suffix a (G.ix e)
  units := {
    place := splitAddr G.V a ha ∘ G.units.place
    bits := G.units.bits
    left e := congrArg (splitAddr G.V a ha) (G.units.left e)
    right e := congrArg (splitAddr G.V a ha) (G.units.right e) }
  park := splitAddr G.V a ha ∘ G.park
  past := G.past ∘ (splitAddr G.V a ha).symm
  frozen v := G.frozen v.1
  N := inGroup a G.N
  C := inGroup a G.C
  ns v z he := by rw [mem_inGroup] at he ⊢; exact ⟨G.ns _ _ he.1, he.2.symm⟩
  cs v z he := by rw [mem_inGroup] at he ⊢; exact ⟨G.cs _ _ he.1, he.2.symm⟩
  sub v z he := by rw [mem_inGroup] at he ⊢; exact ⟨G.sub _ he.1, he.2⟩
  kept := G.kept
  core := G.core
  edge e := (mem_inGroup _ _ _ _).mpr ⟨G.edge e, rfl⟩
  tether q := by
    obtain ⟨hp, hi, hz⟩ := G.tether q
    exact ⟨hp, congrArg (suffix a) hi, (mem_inGroup _ _ _ _).mpr
      ⟨hz, congrArg (ancestor ha) hi.symm⟩⟩

@[simp] theorem regroup_X : (G.regroup a ha).X = G.X := rfl

@[simp] theorem regroup_mass : (G.regroup a ha).mass = G.mass :=
  (splitAddr G.V a ha).symm.sum_comp G.past

@[simp] theorem regroup_rate : (G.regroup a ha).rate = G.rate := by
  rw [rate, rate, regroup_mass]

variable [Fintype T]

theorem regroup_load (p : G.V × Cell h) :
    (G.regroup a ha).load (splitAddr G.V a ha p).1 (splitAddr G.V a ha p).2 =
      G.load p.1 p.2 := by
  let e := splitAddr G.V a ha
  have ex : (exterior G.diagram (e ∘ G.units.place) (e p) : ℝ) = G.tetherLoad p := by
    rw [exterior_comp]
    simp [push, tetherLoad]
  have ed : degree (fun i => Prod.map e e (G.pair i)) (e p) = degree G.pair p := by
    rw [degree_map]
    simp
  have ep : push (e ∘ G.park) L.charge (e p) = push G.park L.charge p := by
    simp [push]
    congr! 2
  change (exterior G.diagram (e ∘ G.units.place) (e p) : ℝ) +
    degree (fun i => Prod.map e e (G.pair i)) (e p) * (u : ℝ) +
    L.scale * push (e ∘ G.park) L.charge (e p) +
    (G.regroup a ha).rate * G.past (e.symm (e p)) = _
  rw [ex, ed, ep, regroup_rate, Equiv.symm_apply_apply]
  rfl

theorem regroup_bounded {Δ D : ℕ} {B : ℝ} (h : G.Bounded Δ D B) :
    (G.regroup a ha).Bounded Δ D B := by
  refine ⟨fun p => ?_, fun p => ?_, fun v x => ?_⟩
  · change (inGroup a G.C p).card ≤ _
    simpa [inGroup] using h.1 p.1
  · change (inGroup a G.N p).card ≤ _
    simpa [inGroup] using h.2.1 p.1
  · obtain ⟨p, hp⟩ := (splitAddr G.V a ha).surjective (v, x)
    have ht := (G.regroup_load a ha p).le.trans (h.2.2 _ _)
    rwa [hp] at ht

end HostNet
end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-! # Projecting simultaneous contractions onto a common host -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

variable {V : Type} {a h : ℕ}

def splitSite : Site (V × Cell a) h ≃ Site V h × Cell a where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun q := ((q.1.1, q.2), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype V]

theorem split_near (N : V → Finset V) (D : ℕ) {p q : Site (V × Cell a) h}
    (he : q ∈ near (inGroup a N) D p) :
    (splitSite p).2 = (splitSite q).2 ∧ (splitSite q).1 ∈ near N D (splitSite p).1 := by
  rcases (mem_near _ _ _ _).mp he with rfl | ⟨hn, hx, h₁, h₂⟩
  · exact ⟨rfl, near_self _ _ _⟩
  obtain ⟨hn, hi⟩ := (mem_inGroup _ _ _ _).mp hn
  exact ⟨hi.symm, (mem_near _ _ _ _).mpr (.inr ⟨hn, hx, h₁, h₂⟩)⟩

private theorem split_cube (N : V → Finset V) (D : ℕ) {p q : Site (V × Cell a) h}
    (he : q ∈ cube (near (inGroup a N) D) p) :
    (splitSite p).2 = (splitSite q).2 ∧ (splitSite q).1 ∈ cube (near N D) (splitSite p).1 := by
  obtain ⟨x, hx, y, hy, hz⟩ := (mem_cube _ _ _).mp he
  obtain ⟨ix, hx⟩ := split_near N D hx
  obtain ⟨iy, hy⟩ := split_near N D hy
  obtain ⟨iz, hz⟩ := split_near N D hz
  exact ⟨ix.trans (iy.trans iz), (mem_cube _ _ _).mpr ⟨_, hx, _, hy, hz⟩⟩

theorem cube_near_card (N : V → Finset V) (D : ℕ) (hD : 0 < D)
    (deg : ∀ v, (N v).card ≤ D) (p : Site V h) :
    (cube (near N D) p).card ≤ (4 * D) ^ 900 := by
  rw [show (900 : ℕ) = 300 * 3 by decide, pow_mul]
  exact cube_card _ (near_card N D hD deg) p

namespace HostNet

variable {F T : Type} {x y : Wire} {u : ℕ} {L : Fringe x y T}

/-- Separate group labels from the slots of the common host. -/
structure Projection (G : HostNet F L h u) (Δ D a : ℕ) where
  W : Type
  [fw : Fintype W]
  place : Site G.V h ≃ W × Cell a
  N : W → Finset W
  C : W → Finset W
  ns : ∀ v z, z ∈ N v → v ∈ N z
  cs : ∀ v z, z ∈ C v → v ∈ C z
  sub : ∀ v, C v ⊆ N v
  frozen : W → Prop
  keep : ∀ p, frozen (place p).1 ↔ G.frozen p.1
  core : ∀ p q, q ∈ cube (near G.C Δ) p → (place p).2 = (place q).2 ∧ (place q).1 ∈ C (place p).1
  full : ∀ p q, q ∈ cube (near G.N D) p → (place p).2 = (place q).2 ∧ (place q).1 ∈ N (place p).1

attribute [instance] Projection.fw

def project (G : HostNet F L h u) (a : ℕ) (ha : a ≤ h) (Δ D : ℕ) (hle : Δ ≤ D) :
    (G.regroup a ha).Projection Δ D a where
  W := Site G.V (h - a)
  place := splitSite
  N := cube (near G.N D)
  C := cube (near G.C Δ)
  ns := cube_symm _ (near_symm G.ns _)
  cs := cube_symm _ (near_symm G.cs _)
  sub := cube_mono _ (near_mono G.sub hle)
  frozen p := G.frozen p.1
  keep _ := Iff.rfl
  core _ _ := split_cube G.C Δ
  full _ _ := split_cube G.N D

end HostNet
end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# Sums of networks sharing a fringe

The budget `n` bounds the selector length in bits. Composition with
selector-dependent choices uses a dependent sum, so each term keeps its
multiplicity even when some of the resulting networks coincide.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.HostNet

open Finset

variable {F T : Type} {x y : Wire} {h u a z b w : ℕ} {L : Fringe x y T}

def seats (G : HostNet F L h u) := Fintype.card G.V * 2 ^ h

theorem seats_le (G : HostNet F L h u) (Q : HostNet F L a z)
    (ha : a ≤ h) {K : ℕ} (hs : Fintype.card Q.V ≤ K * 2 ^ (h - a) * Fintype.card G.V) :
    Q.seats ≤ K * G.seats := by
  unfold seats
  refine (Nat.mul_le_mul_right _ hs).trans_eq ?_
  have he : 2 ^ (h - a) * 2 ^ a = (2 : ℕ) ^ h := by rw [← pow_add, Nat.sub_add_cancel ha]
  rw [← he]
  ring

variable [Field F] {G : HostNet F L h u}

def Expands (G : HostNet F L h u) (n : ℕ) (P : HostNet F L a z → Prop) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (q : I → HostNet F L a z), Fintype.card I ≤ 2 ^ n ∧
    (∀ x y, ∑ i, (q i).diagram.eval x y = G.diagram.eval x y) ∧ ∀ i, G.Preserves (q i) ∧ P (q i)

variable {P P' : HostNet F L a z → Prop} {Q : HostNet F L b w → Prop} {n m : ℕ}

theorem Expands.single (q : HostNet F L a z) (he : ∀ x y, q.diagram.eval x y = G.diagram.eval x y)
    (hp : G.Preserves q) (hq : P q) : G.Expands n P :=
  ⟨Unit, inferInstance, fun _ => q, Nat.one_le_pow _ _ (by decide),
    fun x y => by simpa using he x y, fun _ => ⟨hp, hq⟩⟩

theorem Expands.mono (h₁ : G.Expands n P) (hn : n ≤ m) (h₂ : ∀ q, P q → P' q) :
    G.Expands m P' := by
  obtain ⟨I, _, q, hi, he, h⟩ := h₁
  exact ⟨I, inferInstance, q, hi.trans (Nat.pow_le_pow_right (by decide) hn), he,
    fun i => ⟨(h i).1, h₂ _ (h i).2⟩⟩

theorem Expands.bind (hf : G.Expands n P) (hg : ∀ q, P q → q.Expands m Q) :
    G.Expands (n + m) Q := by
  obtain ⟨I, _, q, hi, he, hp⟩ := hf
  choose J hJ t ht he' hp' using fun i => hg (q i) (hp i).2
  let : ∀ i, Fintype (J i) := hJ
  refine ⟨Σ i, J i, inferInstance, fun p => t p.1 p.2, ?_, ?_, ?_⟩
  · rw [Fintype.card_sigma, pow_add]
    refine le_trans (sum_le_sum (s := univ) fun i _ => ht i) ?_
    simpa only [sum_const, card_univ, Nat.nsmul_eq_mul] using Nat.mul_le_mul_right (2 ^ m) hi
  · intro x y
    rw [Fintype.sum_sigma]
    simp only [he', he]
  · exact fun p => ⟨(hp p.1).1.trans (hp' p.1 p.2).1, (hp' p.1 p.2).2⟩

variable [Fintype T]

omit [Field F] in
theorem Bounded.mono {G : HostNet F L h u} {Δ Δ' D D' : ℕ} {B B' : ℝ}
    (hg : G.Bounded Δ D B) (hΔ : Δ ≤ Δ') (hD : D ≤ D') (hB : B ≤ B') :
    G.Bounded Δ' D' B' :=
  ⟨fun v => (hg.1 v).trans hΔ, fun v => (hg.2.1 v).trans hD,
    fun v i => (hg.2.2 v i).trans hB⟩

end OAI.LinearAlgebra.MatrixExponent.Packing.HostNet
end

/-!
# Tether ends through a sequence of core contractions

The set of possible source positions of a tether depends only on core
degrees, even when the full host has much larger degree. Counting
destinations also pays the ratio of block counts.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.HostNet

open Finset
open scoped Classical

variable {F T : Type} {x y : Wire} {L : Fringe x y T} {h a b u z w : ℕ}
  (G : HostNet F L h u) (Q : HostNet F L a z) (R : HostNet F L b w)

def tip (t : slots x ⊕ slots y) := (G.units.place (portEnd G.diagram t)).1

def reach (v : G.V) : Finset Q.V :=
  (univ.filter fun t => G.tip t = v).image Q.tip

theorem mem_reach {v : G.V} {q : Q.V} :
    q ∈ G.reach Q v ↔ ∃ t, G.tip t = v ∧ Q.tip t = q := by simp [reach]

theorem reach_self (t : slots x ⊕ slots y) : Q.tip t ∈ G.reach Q (G.tip t) :=
  (mem_reach _ _).mpr ⟨t, rfl, rfl⟩

private theorem chain {K K' : ℕ} (hg : ∀ p, (G.reach Q p).card ≤ K)
    (hq : ∀ p, (Q.reach R p).card ≤ K') (v : G.V) : (G.reach R v).card ≤ K * K' := by
  have sub : G.reach R v ⊆ (G.reach Q v).biUnion (Q.reach R) := by
    intro t ht
    obtain ⟨i, rfl, rfl⟩ := (mem_reach _ _).mp ht
    exact mem_biUnion.mpr ⟨Q.tip i, reach_self _ _ i, reach_self _ _ i⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (fun t _ => hq t)).trans ?_
  simpa only [sum_const, Nat.nsmul_eq_mul] using Nat.mul_le_mul_right K' (hg v)

def Tracks (K : ℕ) : Prop :=
  (∀ v, (Q.reach G v).card ≤ K) ∧ (∀ v, (G.reach Q v).card ≤ K * 2 ^ (h - a))

variable {G Q R} {K H : ℕ}

theorem Tracks.mono (p : G.Tracks Q K) (h : K ≤ H) : G.Tracks Q H :=
  ⟨fun v => (p.1 v).trans h, fun v => (p.2 v).trans (Nat.mul_le_mul_right _ h)⟩

theorem Tracks.trans (p : G.Tracks Q K) (q : Q.Tracks R H) (ha : a ≤ h) (hb : b ≤ a) :
    G.Tracks R (H * K) := by
  refine ⟨chain R Q G q.1 p.1, fun v => (chain G Q R p.2 q.2 v).trans_eq ?_⟩
  rw [show h - b = (h - a) + (a - b) by omega, pow_add]
  ring

/-- Individual stations can move to a neighbor's slots. -/
theorem tracks_of_slots {A : Type} [Fintype A] (f : Q.V ≃ G.V × A) (N : G.V → Finset G.V)
    (hN : ∀ u v, v ∈ N u → u ∈ N v) (hsize : ∀ v, (N v).card ≤ K)
    (hpos : 0 < H) (seats : Fintype.card Q.V ≤ H * 2 ^ (h - a) * Fintype.card G.V)
    (loc : ∀ t, (f (Q.tip t)).1 ∈ N (G.tip t)) : G.Tracks Q (K * H) := by
  constructor
  · intro q
    refine (card_le_card (t := N (f q).1) ?_).trans ((hsize _).trans (Nat.le_mul_of_pos_right _ hpos))
    intro v hv
    obtain ⟨t, rfl, rfl⟩ := (mem_reach _ _).mp hv
    exact hN _ _ (loc t)
  intro v
  have bound : Fintype.card A ≤ H * 2 ^ (h - a) := by
    rw [Fintype.card_congr f, Fintype.card_prod, mul_comm (Fintype.card G.V)] at seats
    exact Nat.le_of_mul_le_mul_right seats (Fintype.card_pos_iff.mpr ⟨v⟩)
  have sub : (G.reach Q v).image f ⊆ (N v) ×ˢ univ := by
    intro q hq
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hq
    obtain ⟨t, rfl, rfl⟩ := (mem_reach _ _).mp hz
    exact mem_product.mpr ⟨loc t, mem_univ _⟩
  have hc := card_le_card sub
  rw [card_image_of_injective _ f.injective, card_product, card_univ] at hc
  rw [mul_assoc]
  exact hc.trans (Nat.mul_le_mul (hsize _) bound)

end OAI.LinearAlgebra.MatrixExponent.Packing.HostNet
end

/-!
# Composing grouping steps

The width estimate is affine in the old width and the sum of frozen
charge and slack. The other bounds are multiplicative. Counting seats
(host positions times blocks) makes the slack estimate independent of
how many blocks are grouped at a step.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing

open HostNet

/-- A reduction with subdivision factor `b`, using `n` grouping steps,
full-degree exponent `e` and overhead `K`. The selector length is
bounded in units of the output width, even across composed reductions. -/
structure Reduction (F : Type) [Field F] (Δ Δ' b n e K : ℕ) (ρ C : ℝ) : Prop where
  unit : 0 < b
  overhead : 0 < K
  degree : ∀ D, Δ ≤ D → Δ' ≤ D ^ e
  factor : 0 ≤ ρ
  loss : 0 ≤ C
  run : ∀ {T : Type} [Fintype T] {x y : Wire} {L : Fringe x y T}
    {h u : ℕ} (G : HostNet F L h u) (z r a D M : ℕ) (B σ : ℝ),
    0 < z → u = b * z → u ≤ B → Δ ≤ D → G.Bounded Δ D B → 0 ≤ σ →
    a + n * r ≤ h → K ≤ 2 ^ r → (K : ℝ) * B * G.seats ≤ σ * (2 : ℝ) ^ r → G.X + (L.Z + σ) ≤ (M : ℝ) * z →
    G.Expands (K * M) (fun Q : HostNet F L a z =>
      Q.seats ≤ K * G.seats ∧ Q.Bounded Δ' (D ^ e) (K * B) ∧ Q.X ≤ ρ * G.X + C * (L.Z + σ) ∧
      (Q.mass : ℝ) ≤ G.mass + 2 * (K : ℝ) * (G.X + (L.Z + σ)) ∧ G.Tracks Q K)

namespace Reduction

variable {F : Type} [Field F] {Δ Δ' Δ'' b b' n n' e e' K K' : ℕ} {ρ ρ' C C' : ℝ}

def fee (K : ℕ) (ρ C : ℝ) := K + K * K + ⌈ρ + C + 1⌉₊

theorem comp (p : Reduction F Δ Δ' b n e K ρ C) (q : Reduction F Δ' Δ'' b' n' e' K' ρ' C') :
    Reduction F Δ Δ'' (b * b') (n + n') (e * e') (fee K ρ C * K') (ρ' * ρ) (ρ' * C + C') := by
  let s := ⌈ρ + C + 1⌉₊
  let H := fee K ρ C * K'
  have hk := p.overhead
  have hk' := q.overhead
  have hf : K + K' * s ≤ H := by
    calc
      _ ≤ K * K' + K' * s := Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hk') _
      _ = (K + s) * K' := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold fee; omega)
  have hm : K' * K * K ≤ H := by
    rw [mul_assoc, mul_comm K']
    exact Nat.mul_le_mul_right _ (by unfold fee; omega)
  have hprod : K' * K ≤ H := (Nat.le_mul_of_pos_right _ hk).trans hm
  have hkH : K ≤ H := (Nat.le_add_right _ _).trans hf
  have hkH' : K' ≤ H := (Nat.le_mul_of_pos_right _ hk).trans hprod
  refine ⟨Nat.mul_pos p.unit q.unit, hk.trans_le hkH, ?_, mul_nonneg q.factor p.factor,
    add_nonneg (mul_nonneg q.factor p.loss) q.loss, ?_⟩
  · intro D hd
    rw [pow_mul]
    exact q.degree _ (p.degree _ hd)
  intro T _ x y L h u G z r a D M B σ hz hu huB hD hb hσ ha hr slack budget
  let mid := a + n' * r
  let U := b' * z
  have hB : 0 ≤ B := (Nat.cast_nonneg u).trans huB
  have hL : 0 ≤ L.Z + σ := add_nonneg L.total_nonneg hσ
  have hu' : u = b * U := by unfold U; rw [hu, mul_assoc]
  have hz' : 0 < U := Nat.mul_pos q.unit hz
  have hU : U ≤ u := by rw [hu']; exact Nat.le_mul_of_pos_left _ p.unit
  have hzu : z ≤ U := Nat.le_mul_of_pos_left _ q.unit
  have hs : (K : ℝ) * B * G.seats ≤ σ * (2 : ℝ) ^ r := by
    refine le_trans ?_ slack
    gcongr
  have hl := p.run G U r mid D M B σ hz' hu' huB hD hb hσ
    (by unfold mid; rw [add_mul] at ha; omega) (hkH.trans hr) hs
    (budget.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hzu) (Nat.cast_nonneg _)))
  have sel : K * M + K' * (s * M) ≤ H * M := by
    rw [← mul_assoc, ← add_mul]
    exact Nat.mul_le_mul_right _ hf
  refine (hl.bind (m := K' * (s * M)) ?_).mono sel (fun _ h => h)
  rintro Q ⟨hseat, hbound, hwidth, hist, track⟩
  have hub' : (U : ℝ) ≤ (K : ℝ) * B := calc
    _ ≤ (u : ℝ) := Nat.cast_le.mpr hU
    _ ≤ B := huB
    _ ≤ _ := le_mul_of_one_le_left hB (by exact_mod_cast hk)
  have hs' : (K' : ℝ) * (K * B) * Q.seats ≤ σ * 2 ^ r := calc
    _ ≤ (K' : ℝ) * (K * B) * (K * G.seats) := by gcongr; exact_mod_cast hseat
    _ = ((K' * K * K : ℕ) : ℝ) * B * G.seats := by push_cast; ring
    _ ≤ (H : ℝ) * B * G.seats := by gcongr
    _ ≤ _ := slack
  have hQ : Q.X + (L.Z + σ) ≤ (s : ℝ) * (G.X + (L.Z + σ)) := calc
    _ ≤ (ρ + C + 1) * (G.X + (L.Z + σ)) := by
      nlinarith only [hwidth, mul_nonneg p.factor hL,
        mul_nonneg p.loss (Nat.cast_nonneg (α := ℝ) G.X), Nat.cast_nonneg (α := ℝ) G.X]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  have ht : Q.X + (L.Z + σ) ≤ ((s * M : ℕ) : ℝ) * z := by
    rw [Nat.cast_mul, mul_assoc]
    exact hQ.trans (mul_le_mul_of_nonneg_left budget (Nat.cast_nonneg _))
  have hh := q.run Q z r a (D ^ e) (s * M) _ σ hz rfl hub' (p.degree _ hD) hbound hσ
    le_rfl (hkH'.trans hr) hs' ht
  refine hh.mono le_rfl ?_
  rintro R ⟨hseat', hbound', hwidth', hist', track'⟩
  refine ⟨hseat'.trans ?_, hbound'.mono le_rfl (pow_mul _ _ _).ge ?_, ?_, ?_,
    (track.trans track' (by unfold mid; rw [add_mul] at ha; omega) (Nat.le_add_right _ _)).mono hprod⟩
  · exact (Nat.mul_le_mul_left _ hseat).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hprod)
  · rw [← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hprod) hB
  · have hw := mul_le_mul_of_nonneg_left hwidth q.factor
    linarith
  · calc
      (R.mass : ℝ) ≤ Q.mass + 2 * (K' : ℝ) * (Q.X + (L.Z + σ)) := hist'
      _ ≤ (G.mass + 2 * (K : ℝ) * (G.X + (L.Z + σ))) +
          2 * (K' : ℝ) * ((s : ℝ) * (G.X + (L.Z + σ))) :=
        add_le_add hist (mul_le_mul_of_nonneg_left hQ (by positivity))
      _ = G.mass + 2 * ((K + K' * s : ℕ) : ℝ) * (G.X + (L.Z + σ)) := by push_cast; ring
      _ ≤ G.mass + 2 * (H : ℝ) * (G.X + (L.Z + σ)) := by gcongr

end Reduction
end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Packing.Delivery -/
/-!
# Terminal loads at a good base

Loads and reserved capacities are measured in units of `F B`. The
reservation slots depend only on capacities. The assignment of units
to slots on a contact can be used at both ends of that contact.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

variable {T : Type} [Fintype T] {Y : ℕ}

private theorem assign_load (l : T → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hl : ∀ t, 0 ≤ l t ∧ l t ≤ D) (hY : 0 < Y) :
    ∃ p : T → Fin Y, ∀ i, (∑ t, if p t = i then l t else 0) * Y ≤ (∑ t, l t) + D * Y := by
  have : Nonempty (Fin Y) := ⟨⟨0, hY⟩⟩
  have aux (s : Finset T) : ∃ p : T → Fin Y, ∀ i,
      (∑ t ∈ s, if p t = i then l t else 0) * Y ≤ (∑ t ∈ s, l t) + D * Y := by
    induction s using Finset.induction with
    | empty => exact ⟨fun _ => ⟨0, hY⟩, fun _ => by simp [mul_nonneg hD]⟩
    | @insert t s ht ih =>
      obtain ⟨p, hp⟩ := ih
      have avg : (∑ i : Fin Y, (∑ a ∈ s, if p a = i then l a else 0) * Y) ≤
          ∑ _i : Fin Y, ∑ a ∈ s, l a := by
        rw [← sum_mul, sum_comm]
        simp [mul_comm]
      obtain ⟨j, _, hj⟩ := exists_le_of_sum_le univ_nonempty avg
      refine ⟨Function.update p t j, fun i => ?_⟩
      have same : (∑ a ∈ s, if Function.update p t j a = i then l a else 0) =
          ∑ a ∈ s, if p a = i then l a else 0 := by
        refine sum_congr rfl fun a ha => ?_
        rw [Function.update_of_ne (show a ≠ t from fun e => ht (e ▸ ha))]
      rw [sum_insert ht, sum_insert ht, Function.update_self, same]
      by_cases he : j = i
      · subst i
        rw [if_pos rfl, add_mul]
        have := mul_le_mul_of_nonneg_right (hl t).2 (Nat.cast_nonneg Y)
        linarith [(hl t).1]
      · rw [if_neg he, zero_add]
        linarith [hp i, (hl t).1]
  exact aux univ

/-- Assign each old tensor whole to one input terminal. -/
theorem input_terminals (hY : 0 < Y) (l : T → ℝ) (hs : ∑ t, l t ≤ 2)
    (hl : ∀ t, 0 ≤ l t ∧ l t * Y ≤ 1) :
    ∃ p : T → Fin Y, ∀ i, (∑ t, if p t = i then l t else 0) * Y ≤ 3 := by
  have hy : (0 : ℝ) < Y := Nat.cast_pos.mpr hY
  obtain ⟨p, hp⟩ := assign_load l (1 / Y) (by positivity)
    (fun t => ⟨(hl t).1, (le_div_iff₀ hy).mpr (hl t).2⟩) hY
  rw [div_mul_cancel₀ _ hy.ne'] at hp
  exact ⟨p, fun i => by linarith [hp i]⟩

/-- Reserve disjoint output terminals using the contact capacities alone. -/
theorem reserve_terminals (c : T → ℝ) (hc : ∀ t, 0 ≤ c t)
    (hs : ∑ t, c t ≤ 2) (hcount : 4 * Fintype.card T ≤ Y) :
    Nonempty ((Σ t, Fin ⌈c t * Y / 8⌉₊) ↪ Fin Y) := by
  apply Function.Embedding.nonempty_of_card_le
  simp only [Fintype.card_sigma, Fintype.card_fin]
  have hy : (0 : ℝ) ≤ Y := Nat.cast_nonneg _
  have hnum : (4 : ℝ) * Fintype.card T ≤ Y := by exact_mod_cast hcount
  have ht (t : T) : (⌈c t * Y / 8⌉₊ : ℝ) ≤ c t * Y / 8 + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (hc t) hy) (by norm_num))).le
  have hsum := sum_le_sum (fun t (_ : t ∈ univ) => ht t)
  rw [sum_add_distrib, ← sum_div, ← sum_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at hsum
  have := mul_le_mul_of_nonneg_right hs hy
  exact_mod_cast (show (∑ t, (⌈c t * Y / 8⌉₊ : ℝ)) ≤ Y by linarith)

/-- One slot choice per unit suffices at both endpoints of a contact. -/
theorem contact_terminals (hY : 0 < Y) (l : T → ℝ) (c : ℝ) (hc : 0 < c)
    (hs : ∑ t, l t ≤ c) (hl : ∀ t, 0 ≤ l t ∧ l t * Y ≤ 1) :
    ∃ p : T → Fin ⌈c * Y / 8⌉₊, ∀ i, (∑ t, if p t = i then l t else 0) * Y ≤ 9 := by
  have hy : (0 : ℝ) < Y := Nat.cast_pos.mpr hY
  let r := ⌈c * Y / 8⌉₊
  have hr : 0 < r := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨p, hp⟩ := assign_load l (1 / Y) (by positivity)
    (fun t => ⟨(hl t).1, (le_div_iff₀ hy).mpr (hl t).2⟩) hr
  refine ⟨p, fun i => le_of_mul_le_mul_right ?_ (Nat.cast_pos.mpr hr : (0 : ℝ) < r)⟩
  have hslot : c * Y / 8 ≤ (r : ℝ) := Nat.le_ceil _
  have hload := mul_le_mul_of_nonneg_right (hp i) hy.le
  have hsum := mul_le_mul_of_nonneg_right hs hy.le
  rw [add_mul, mul_right_comm (1 / (Y : ℝ)), div_mul_cancel₀ _ hy.ne', one_mul] at hload
  linarith

/-- Place a good base's demand matrix on permutations with total normalized
width at most ten. Each layer has `Y` rows of `w` ports of width `u`. -/
theorem good_base_layers (hY : 0 < Y) {w : ℕ} (hw : 0 < w) (u : ℝ) (hu : 0 < u)
    (overhead : (Y : ℝ) ^ 2 * w * u ≤ 1) (a : Fin Y → Fin Y → ℕ)
    (rows : ∀ i, (∑ j, (a i j : ℝ)) * Y * u ≤ 9)
    (cols : ∀ j, (∑ i, (a i j : ℝ)) * Y * u ≤ 9) :
    ∃ (n : ℕ) (σ : Fin n → Equiv.Perm (Fin Y)), (n : ℝ) * Y * w * u ≤ 10 ∧
      ∀ i j, Nonempty (Fin (a i j) ↪ {t // σ t i = j} × Fin w) := by
  have hpos : 0 < (Y : ℝ) * u := mul_pos (Nat.cast_pos.mpr hY) hu
  let U := ⌊9 / ((Y : ℝ) * u)⌋₊
  have small (g : Fin Y → ℕ) (hg : (∑ i, (g i : ℝ)) * Y * u ≤ 9) : ∑ i, g i ≤ U := by
    apply Nat.le_floor
    rw [le_div_iff₀ hpos, Nat.cast_sum, ← mul_assoc]
    exact hg
  obtain ⟨σ, hσ⟩ := rotor_placement a U w hw (fun i => small _ (rows i)) (fun j => small _ (cols j))
  refine ⟨_, σ, ?_, hσ⟩
  have hU : (U : ℝ) * Y * u ≤ 9 * 1 := by
    rw [mul_assoc, mul_one, ← le_div_iff₀ hpos]
    exact Nat.floor_le (by positivity)
  simpa only [Fintype.card_fin, mul_one] using rotor_cost U Y w u 1 hu.le hU overhead

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-! # Consistent delivery slots at both ends of each contact -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

/-- Assign a slot to each unit once, independently of the endpoint. A
contact carrying no units needs no slots, even when its capacity is zero. -/
theorem delivery_slots {A W : Type} [Fintype A] (edge : A → W) (cap : W → ℝ)
    (Y : ℕ) (hY : 0 < Y) (u : ℝ) (hu : 0 < u) (hunit : u * Y ≤ 1)
    (bound : ∀ w, (∑ a, if edge a = w then u else 0) ≤ cap w) :
    ∃ s : A → ℕ, (∀ a, s a < ⌈cap (edge a) * Y / 8⌉₊) ∧
      (∀ w k, (∑ a, if edge a = w ∧ s a = k then u else 0) * Y ≤ 9) := by
  have assign (w : W) :
      ∃ t : A → ℕ, (∀ a, edge a = w → t a < ⌈cap w * Y / 8⌉₊) ∧
        ∀ k, (∑ a, if edge a = w ∧ t a = k then u else 0) * Y ≤ 9 := by
    by_cases hw : ∃ a, edge a = w
    · let l (a : A) := if edge a = w then u else 0
      have hl (a : A) : 0 ≤ l a ∧ l a * Y ≤ 1 := by
        by_cases ha : edge a = w <;> simp [l, ha, hunit, hu.le]
      have hc : 0 < cap w := by
        obtain ⟨a, ha⟩ := hw
        exact lt_of_lt_of_le (sum_pos' (fun i _ => (hl i).1)
          ⟨a, mem_univ a, by simpa [l, ha] using hu⟩) (bound w)
      obtain ⟨p, hp⟩ := contact_terminals hY l (cap w) hc (bound w) hl
      refine ⟨fun a => (p a).val, fun a _ => (p a).isLt, ?_⟩
      intro k
      by_cases hk : k < ⌈cap w * Y / 8⌉₊
      · simpa only [and_comm (a := edge _ = w), ite_and, l, Fin.ext_iff] using hp ⟨k, hk⟩
      · have hn (a : A) : (p a).val ≠ k := fun e => hk (e ▸ (p a).isLt)
        simp [hn]
    · push Not at hw
      exact ⟨fun _ => 0, by simp [hw], by simp [hw]⟩
  choose t ht hcap using assign
  refine ⟨fun a => t (edge a) a, fun a => ht _ a rfl, fun w k => ?_⟩
  have he (a : A) : (edge a = w ∧ t (edge a) a = k) ↔ (edge a = w ∧ t w a = k) := by
    by_cases ha : edge a = w <;> simp [ha]
  simpa only [he] using hcap w k

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# Leaves of a dyadic partition

A mark splits its cell into two children. Following the prefix of a point
until the first unsplit cell gives its unique leaf.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

variable (M : (i : ℕ) → Cell i → Prop) {h i : ℕ}

/-- The cells reached by splitting marked cells, including the root. -/
def Reached (i : ℕ) (c : Cell i) : Prop :=
  ∀ j (hj : j < i), M j (ancestor hj.le c)

def Leaf (i : ℕ) (c : Cell i) : Prop :=
  Reached M i c ∧ ¬M i c

def leaves (h : ℕ) : Finset (Σ i, Cell i) :=
  (range (h + 1)).sigma fun i => univ.filter (Leaf M i)

@[simp] theorem mem_leaves (c : Σ i, Cell i) :
    c ∈ leaves M h ↔ c.1 ≤ h ∧ Leaf M c.1 c.2 := by
  simp [leaves]

private theorem stop_exists (x : Cell h) :
    ∃ i, ∀ hi : i < h, ¬M i (ancestor hi.le x) :=
  ⟨h, fun hi => (lt_irrefl h hi).elim⟩

/-- Stop at the first unmarked prefix, or at full depth. -/
def leafDepth (x : Cell h) : ℕ :=
  Nat.find (stop_exists M x)

theorem leafDepth_le (x : Cell h) : leafDepth M x ≤ h :=
  Nat.find_min' (stop_exists M x) fun hi => (lt_irrefl h hi).elim

theorem leafDepth_le_of_unmarked (x : Cell h) (hi : i ≤ h) (hc : ¬M i (ancestor hi x)) :
    leafDepth M x ≤ i :=
  Nat.find_min' (stop_exists M x) fun _ => hc

theorem marked_before_leaf (x : Cell h) (hi : i ≤ h) (hd : i < leafDepth M x) :
    M i (ancestor hi x) := by
  by_contra hn
  exact hd.not_ge (leafDepth_le_of_unmarked M x hi hn)

theorem leafDepth_spec (x : Cell h) (hstop : ¬M h x) :
    Leaf M (leafDepth M x) (ancestor (leafDepth_le M x) x) := by
  refine ⟨fun j hj => marked_before_leaf M x (hj.le.trans (leafDepth_le M x)) hj, ?_⟩
  have hm : ∀ i (hi : i ≤ h), i = h → ¬M i (ancestor hi x) := by
    rintro _ _ rfl
    exact hstop
  rcases (leafDepth_le M x).lt_or_eq with hl | he
  · exact Nat.find_spec (stop_exists M x) hl
  · exact hm _ _ he

def leafAt (x : Cell h) : Σ i, Cell i :=
  ⟨leafDepth M x, ancestor (leafDepth_le M x) x⟩

theorem leafAt_mem (x : Cell h) (hstop : ¬M h x) :
    leafAt M x ∈ leaves M h :=
  (mem_leaves M _).mpr ⟨leafDepth_le M x, leafDepth_spec M x hstop⟩

/-- The fiber over a leaf consists of precisely the points with that prefix. -/
theorem leafAt_eq_iff (x : Cell h) {c : Cell i} (hi : i ≤ h) (hl : Leaf M i c) :
    leafAt M x = ⟨i, c⟩ ↔ ancestor hi x = c := by
  constructor
  · intro he
    have hd : leafDepth M x = i := congrArg Sigma.fst he
    subst i
    exact eq_of_heq (Sigma.mk.inj he).2
  · rintro rfl
    have hd : leafDepth M x = i := by
      refine le_antisymm (leafDepth_le_of_unmarked M x hi hl.2) (le_of_not_gt ?_)
      intro hlt
      exact Nat.find_spec (stop_exists M x) (hlt.trans_le hi) (hl.1 _ hlt)
    subst i
    rfl

/-- A leaf of depth `i` contains exactly `2 ^ (h-i)` points, even
after a common permutation of the indices. -/
theorem card_leafAt (π : Equiv.Perm (Cell h)) {c : Σ i, Cell i} (hc : c ∈ leaves M h) :
    (univ.filter fun x => leafAt M (π x) = c).card = 2 ^ (h - c.1) := by
  obtain ⟨i, c⟩ := c
  obtain ⟨hi, hl⟩ := (mem_leaves M _).mp hc
  rw [← card_prefix hi c, Fintype.card_subtype]
  apply card_equiv π
  intro x
  simpa only [mem_filter, mem_univ, true_and] using leafAt_eq_iff M (π x) hi hl

/-- A split propagated up by `d` levels costs at most `d` levels of depth
at a common point. -/
theorem leafDepth_le_add (N : (i : ℕ) → Cell i → Prop) (d : ℕ)
    (propagate : ∀ i, i + d < h → ∀ c : Cell (i + d),
      M (i + d) c → N i (ancestor (Nat.le_add_right i d) c))
    (x : Cell h) : leafDepth M x ≤ leafDepth N x + d := by
  apply le_of_not_gt
  intro bad
  have hi := bad.trans_le (leafDepth_le M x)
  have hm := marked_before_leaf M x hi.le bad
  exact Nat.find_spec (stop_exists N x) ((Nat.le_add_right _ _).trans_lt hi)
    (propagate _ hi _ hm)

private theorem split_level (hc : ∀ c, M i c → Reached M i c) :
    (univ.filter (M i)).card + (univ.filter (Leaf M i)).card =
      (univ.filter (Reached M i)).card := by
  let s := univ.filter (Reached M i)
  have hm : s.filter (M i) = univ.filter (M i) := by
    ext c
    simp only [s, mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨hc c h, h⟩⟩
  have hl : s.filter (fun c => ¬M i c) = univ.filter (Leaf M i) := by
    ext c
    simp [s, Leaf]
  rw [← hm, ← hl]
  exact card_filter_add_card_filter_not _

private theorem reached_succ (hc : ∀ c, M i c → Reached M i c) :
    (univ.filter (Reached M (i + 1))).card = 2 * (univ.filter (M i)).card := by
  have he : (univ.filter (Reached M (i + 1))).card =
      ((univ : Finset (ZMod 2)) ×ˢ univ.filter (M i)).card := by
    apply card_equiv (Fin.snocEquiv (fun _ : Fin (i + 1) => ZMod 2)).symm
    intro c
    simp only [mem_filter, mem_univ, true_and, mem_product]
    change Reached M (i + 1) c ↔ M i (ancestor (Nat.le_succ i) c)
    refine ⟨fun h => h i (Nat.lt_succ_self i), fun hm j hj => ?_⟩
    rcases (Nat.le_of_lt_succ hj).lt_or_eq with hl | rfl
    · exact hc _ hm j hl
    · exact hm
  simpa using he

/-- Each marked cell adds one leaf. -/
theorem card_leaves (closed : ∀ i, i ≤ h → ∀ c, M i c → Reached M i c)
    (stop : ∀ c, ¬M h c) :
    (leaves M h).card = 1 + ∑ i ∈ range h, (univ.filter (M i)).card := by
  have aux : ∀ k, k ≤ h →
      (leaves M k).card + (univ.filter (M k)).card =
        1 + ∑ i ∈ range k, (univ.filter (M i)).card := by
    intro k hk
    induction k with
    | zero =>
      have he := split_level M (closed _ hk)
      have hr : univ.filter (Reached M 0) = univ := by ext; simp [Reached]
      rw [hr] at he
      simpa [leaves, card_sigma, add_comm] using he
    | succ k ih =>
      have hp := ih ((Nat.le_succ k).trans hk)
      have he := split_level M (closed _ hk)
      rw [reached_succ M (closed _ ((Nat.le_succ k).trans hk))] at he
      simp only [leaves, card_sigma] at hp ⊢
      rw [sum_range_succ, sum_range_succ (fun i => (univ.filter (M i)).card)]
      omega
  simpa [stop] using aux h le_rfl

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# Units routed through a good base

The demand units are individually named. After assigning input items and
reserving output terminals, place each unit in a distinct port at each end
of its permutation layer.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

variable {Y w : ℕ} {A T O : Type} [Fintype A] [Fintype T]

private theorem route_layers (hY : 0 < Y) (hw : 0 < w) (u : ℝ) (hu : 0 < u)
    (overhead : (Y : ℝ) ^ 2 * w * u ≤ 1) (p q : A → Fin Y)
    (hp : ∀ i, (∑ a, if p a = i then u else 0) * Y ≤ 9)
    (hq : ∀ j, (∑ a, if q a = j then u else 0) * Y ≤ 9) :
    ∃ (n : ℕ) (σ : Fin n → Equiv.Perm (Fin Y)) (r : A → Fin n × Fin w),
      (n : ℝ) * Y * w * u ≤ 10 ∧
      (∀ a, σ (r a).1 (p a) = q a) ∧
      Function.Injective (fun a => (p a, r a)) ∧ Function.Injective (fun a => (q a, r a)) := by
  let m (i j : Fin Y) := (univ.filter fun a => p a = i ∧ q a = j).card
  have count (i j : Fin Y) : (m i j : ℝ) * u = ∑ a, if p a = i ∧ q a = j then u else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  have rows i : (∑ j, (m i j : ℝ)) * Y * u ≤ 9 := by
    rw [mul_right_comm, sum_mul]
    simp_rw [count]
    rw [sum_comm]
    simpa [and_comm (a := p _ = i), ite_and] using hp i
  have cols j : (∑ i, (m i j : ℝ)) * Y * u ≤ 9 := by
    rw [mul_right_comm, sum_mul]
    simp_rw [count]
    rw [sum_comm]
    simpa [ite_and] using hq j
  obtain ⟨n, σ, hcost, layers⟩ := good_base_layers hY hw u hu overhead m rows cols
  have slots i j : ∃ f : {a // p a = i ∧ q a = j} → Fin n × Fin w,
      Function.Injective f ∧ ∀ a, σ (f a).1 i = j := by
    obtain ⟨e⟩ := layers i j
    let g := (Fintype.equivFinOfCardEq
      (show Fintype.card {a // p a = i ∧ q a = j} = m i j from Fintype.card_subtype _)).toEmbedding.trans e
    refine ⟨fun a => ((g a).1.val, (g a).2), ?_, fun a => (g a).1.property⟩
    intro a b eq
    exact g.injective (Prod.ext (Subtype.ext (Prod.mk.inj eq).1) (Prod.mk.inj eq).2)
  choose f hf hs using slots
  let r (a : A) := f (p a) (q a) ⟨a, rfl, rfl⟩
  have hr a : σ (r a).1 (p a) = q a := hs _ _ _
  have he a i j (hi : p a = i) (hj : q a = j) : r a = f i j ⟨a, hi, hj⟩ := by
    subst i; subst j; rfl
  have inj : Function.Injective (fun a => (p a, r a)) := by
    intro a b eq
    obtain ⟨hi, heq⟩ := Prod.mk.inj eq
    have hj : q a = q b := by rw [← hr a, ← hr b, heq, hi]
    rw [he a _ _ hi hj, he b _ _ rfl rfl] at heq
    exact congrArg Subtype.val (hf _ _ heq)
  refine ⟨n, σ, r, hcost, hr, inj, ?_⟩
  intro a b eq
  obtain ⟨hj, heq⟩ := Prod.mk.inj eq
  rw [← hr a, ← hr b, heq] at hj
  exact inj (Prod.ext ((σ _).injective hj) heq)

/-- Route named units, keeping all input items whole and respecting the
predetermined assignment to reserved output slots. -/
theorem route_good_base (hY : 0 < Y) (hw : 0 < w) (u : ℝ) (hu : 0 < u)
    (overhead : (Y : ℝ) ^ 2 * w * u ≤ 1) (src : A → T) (dst : A → O) (out : O ↪ Fin Y)
    (l : T → ℝ) (total : ∑ t, l t ≤ 2) (item : ∀ t, 0 ≤ l t ∧ l t * Y ≤ 1)
    (hs : ∀ t, (∑ a, if src a = t then u else 0) ≤ l t)
    (hd : ∀ o, (∑ a, if dst a = o then u else 0) * Y ≤ 9) :
    ∃ (p : T → Fin Y) (n : ℕ) (σ : Fin n → Equiv.Perm (Fin Y)) (r : A → Fin n × Fin w),
      (∀ i, (∑ t, if p t = i then l t else 0) * Y ≤ 3) ∧ (n : ℝ) * Y * w * u ≤ 10 ∧
      (∀ a, σ (r a).1 (p (src a)) = out (dst a)) ∧
      Function.Injective (fun a => (p (src a), r a)) ∧
      Function.Injective (fun a => (out (dst a), r a)) := by
  obtain ⟨p, hp⟩ := input_terminals hY l total item
  have source i : (∑ a, if p (src a) = i then u else 0) * Y ≤ 9 := by
    refine le_trans ?_ ((hp i).trans (by norm_num : (3 : ℝ) ≤ 9))
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    calc
      _ = ∑ t, ∑ a, if src a = t then (if p t = i then u else 0) else 0 := by
        rw [sum_comm]
        simp
      _ ≤ _ := by
        refine sum_le_sum fun t _ => ?_
        split_ifs with h
        · exact hs t
        · simp
  have dest j : (∑ a, if out (dst a) = j then u else 0) * Y ≤ 9 := by
    by_cases hr : ∃ o, out o = j
    · obtain ⟨o, rfl⟩ := hr
      simpa only [out.injective.eq_iff] using hd o
    · push Not at hr
      simp [hr]
  obtain ⟨n, σ, r, hh⟩ := route_layers hY hw u hu overhead _ _ source dest
  exact ⟨p, n, σ, r, hp, hh⟩

variable {V : Type}

/-- Each contact between two base cells has a slot at either endpoint. -/
abbrev BaseContact (base : V → ℕ) (ends : A → Bool → V) (v : V) (z : Cell (base v)) :=
  {e : Σ c : A, Bool × Cell (contactDepth base ends c) //
    contactEnd base ends ⟨e.1, e.2.2⟩ e.2.1 = ⟨v, z⟩}

/-- The capacities at both ends of a contact prescribe the same number
of slots. This reservation precedes the choice of a permutation. -/
theorem reserve_base (base : V → ℕ) (ends : A → Bool → V) (v : V) (z : Cell (base v))
    (s : ℕ) (D : ℝ) (hD : 0 < D) (y : A → ℝ) (hy : ∀ c, 0 ≤ y c)
    (gap : ∀ c t, ends c t = v → contactDepth base ends c ≤ base v + s)
    (degree : (∑ c, ∑ t : Bool, if ends c t = v then (1 : ℝ) else 0) ≤ D)
    (mass : (∑ c, ∑ t : Bool, if ends c t = v then y c else 0) ≤ (2 : ℝ) ^ (base v))
    (enough : 4 * (D * (2 : ℝ) ^ s) ≤ Y) :
    let cap := fun c => y c / (2 : ℝ) ^ (contactDepth base ends c) + 1 / (D * (2 : ℝ) ^ s)
    Nonempty ((Σ e : BaseContact base ends v z, Fin ⌈cap e.val.1 * Y / 8⌉₊) ↪ Fin Y) := by
  intro cap
  let C := BaseContact base ends v z
  have sum_contacts (l : A → ℝ) : (∑ e : C, l e.val.1) =
      ∑ c, ∑ t, ∑ w, if contactEnd base ends ⟨c, w⟩ t = ⟨v, z⟩ then l c else 0 := by
    let p (e : Σ c : A, Bool × Cell (contactDepth base ends c)) :=
      contactEnd base ends ⟨e.1, e.2.2⟩ e.2.1 = ⟨v, z⟩
    rw [← sum_subtype (univ.filter p) (fun _ => mem_filter_univ _) (fun e => l e.1)]
    simp only [sum_filter, Fintype.sum_sigma, Fintype.sum_prod_type, p]
  apply reserve_terminals (fun e : C => cap e.val.1)
  · intro e
    have := hy e.val.1
    unfold cap
    positivity
  · rw [sum_contacts]
    exact reservation_bound base ends y v z s D hD gap degree mass
  · have hc : (Fintype.card C : ℝ) ≤ D * (2 : ℝ) ^ s := by
      have hb := reservation_count base ends v z s D gap degree
      rw [← sum_contacts (fun _ => 1)] at hb
      simpa using hb
    exact_mod_cast (show (4 : ℝ) * Fintype.card C ≤ Y by linarith)

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# Routing all good units through reserved output terminals

Choose the same link slot at both ends, then apply the per-base routing
theorem independently at each leaf. No rotor layers are needed on leaves
without good demand.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing

open Finset
open scoped Classical

theorem sub_sum {P : Type} [Fintype P] (p : P → Prop) [DecidablePred p] (l : P → ℝ) :
    (∑ t : {i // p i}, l t.val) = ∑ t, if p t then l t else 0 := by
  rw [← sum_subtype (univ.filter p) (fun _ => mem_filter_univ _) l, sum_filter]

private theorem units_mono {A B : Type} [Fintype A] [Fintype B]
    (u : ℝ) (hu : 0 ≤ u) (s : A → Prop) (t : B → Prop) [DecidablePred t]
    (f : A → B) (hs : ∀ a, s a → t (f a))
    (hi : ∀ a b, s a → s b → f a = f b → a = b) :
    (∑ a, if s a then u else 0) ≤ ∑ b, if t b then u else 0 := by
  simp only [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card_of_injOn f ?_ ?_)) hu
  · intro a ha
    exact mem_filter_univ _ |>.mpr (hs a ((mem_filter.mp ha).2))
  · intro a ha b hb he
    exact hi a b (mem_filter.mp ha).2 (mem_filter.mp hb).2 he

variable {P U X W : Type} [Fintype P] [Fintype U]

omit [Fintype P] in
/-- Bounds at either end of a routing problem, independent of the
particular balanced choice of slots. -/
theorem delivery_bound (leaf : P → X) (point : U → Bool → P) (good : U → Prop)
    (edge : U → W) (outLeaf : W → Bool → X) (cap : W → ℝ) (Y : ℕ) (l : P → ℝ) (u : ℝ)
    (hu : 0 < u) (agree : ∀ a, good a → ∀ t, leaf (point a t) = outLeaf (edge a) t)
    (slot : ∀ a : {i // good i}, Fin ⌈cap (edge a.val) * Y / 8⌉₊)
    (hs : ∀ p, push (Function.uncurry point) (fun _ => u) p ≤ l p)
    (bound : ∀ i k,
      (∑ a : {a // good a}, if edge a.val = i ∧ (slot a).val = k then u else 0) * Y ≤ 9)
    (x : X) :
    let src (q : GoodEnd leaf point good x) : {p // leaf p = x} :=
      ⟨point q.val.1.val q.val.2, q.property⟩
    let dst := portOf leaf point good edge outLeaf cap Y agree slot (x := x)
    (∀ t, push src (fun _ => u) t ≤ l t.val) ∧ (∀ o, push dst (fun _ => u) o * Y ≤ 9) := by
  let T x := {p // leaf p = x}
  let Q x := GoodEnd leaf point good x
  let src x (q : Q x) : T x := ⟨point q.val.1.val q.val.2, q.property⟩
  let dst x (q : Q x) := portOf leaf point good edge outLeaf cap Y agree slot q
  have srcBound x (t : T x) : push (src x) (fun _ => u) t ≤ l t.val := by
    apply le_trans _ (hs t.val)
    apply units_mono u hu.le _ _ (fun q : Q x => (q.val.1.val, q.val.2))
    · intro q hq
      exact congrArg Subtype.val hq
    · intro a b _ _ h
      exact Subtype.ext (Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2)
  have dstBound x (o : Port outLeaf cap Y x) :
      push (dst x) (fun _ => u) o * Y ≤ 9 := by
    apply le_trans _ (bound o.1.val.1 o.2.val)
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg Y)
    apply units_mono u hu.le _ _ (fun q : Q x => q.val.1)
    · intro q hq
      exact ⟨congrArg (fun a => a.1.val.1) hq, congrArg (fun a => a.2.val) hq⟩
    · intro a b ha hb h
      exact Subtype.ext (Prod.ext h (congrArg (fun a => a.1.val.2) (ha.trans hb.symm)))
  exact ⟨srcBound x, dstBound x⟩

/-- All widths are measured in units of the common base capacity. -/
theorem deliver (leaf : P → X) (point : U → Bool → P) (good : U → Prop)
    (edge : U → W) (outLeaf : W → Bool → X) (cap : W → ℝ) (Y w : ℕ)
    (out : ∀ x, Port outLeaf cap Y x ↪ Fin Y) (l : P → ℝ) (u : ℝ)
    (hY : 0 < Y) (hw : 0 < w) (hu : 0 < u) (overhead : (Y : ℝ) ^ 2 * w * u ≤ 1)
    (agree : ∀ a, good a → ∀ t, leaf (point a t) = outLeaf (edge a) t)
    (total : ∀ x, push leaf l x ≤ 2) (item : ∀ p, 0 ≤ l p ∧ l p * Y ≤ 1)
    (hs : ∀ p, push (Function.uncurry point) (fun _ => u) p ≤ l p)
    (hd : ∀ i, push edge (fun a => if good a then u else 0) i ≤ cap i) :
    Nonempty (Delivery leaf point good edge outLeaf cap Y w out l u) := by
  have hunit : u * Y ≤ 1 := calc
    _ ≤ (Y : ℝ) ^ 2 * w * u := by
      rw [mul_comm u]
      apply mul_le_mul_of_nonneg_right _ hu.le
      exact_mod_cast (show Y ≤ Y ^ 2 * w from (by nlinarith [Nat.mul_le_mul_left (Y ^ 2) hw]))
    _ ≤ 1 := overhead
  let A := {i // good i}
  have hcap (i : W) : (∑ a : A, if edge a.val = i then u else 0) ≤ cap i := by
    apply le_trans _ (hd i)
    rw [sub_sum good (fun a => if edge a = i then u else 0)]
    exact sum_le_sum fun a _ => by dsimp; split_ifs <;> rfl
  obtain ⟨s, hslot, bound⟩ := delivery_slots (fun a : A => edge a.val) cap Y hY u hu hunit hcap
  let slot (a : A) : Fin ⌈cap (edge a.val) * Y / 8⌉₊ := ⟨s a, hslot a⟩
  let T x := {p // leaf p = x}
  let Q x := GoodEnd leaf point good x
  let src x (q : Q x) : T x := ⟨point q.val.1.val q.val.2, q.property⟩
  let dst x (q : Q x) := portOf leaf point good edge outLeaf cap Y agree slot q
  have hroute := delivery_bound leaf point good edge outLeaf cap Y l u hu agree slot hs bound
  have route (x : X) :
      ∃ (p : T x → Fin Y) (n : ℕ) (σ : Fin n → Equiv.Perm (Fin Y)) (r : Q x → Fin n × Fin w),
        (∀ i, (∑ t, if p t = i then l t.val else 0) * Y ≤ 3) ∧
        (n : ℝ) * Y * w * u ≤ 10 ∧ (IsEmpty (Q x) → n = 0) ∧
        (∀ a, σ (r a).1 (p (src x a)) = out x (dst x a)) ∧
        Function.Injective (fun a => (p (src x a), r a)) ∧
        Function.Injective (fun a => (out x (dst x a), r a)) := by
    obtain ⟨p, n, σ, r, hp, hn, hr⟩ := route_good_base hY hw u hu overhead
      (src x) (dst x) (out x) (fun t => l t.val)
      ((sub_sum _ _).le.trans (total x)) (fun t => item t.val) (hroute x).1 (hroute x).2
    by_cases h : IsEmpty (Q x)
    · exact ⟨p, 0, Fin.elim0, isEmptyElim, hp, by simp, fun _ => rfl,
        isEmptyElim, isEmptyElim, isEmptyElim⟩
    · exact ⟨p, n, σ, r, hp, hn, fun he => (h he).elim, hr⟩
  choose p n σ r hp hn he hr hi ho using route
  let terminal (a : P) := p (leaf a) ⟨a, rfl⟩
  have ht x (t : T x) : terminal t.val = p x t := by
    rcases t with ⟨a, rfl⟩
    rfl
  have hq x (q : Q x) : terminal (point q.val.1.val q.val.2) = p x (src x q) := ht x (src x q)
  refine ⟨⟨agree, slot, terminal, n, σ, r, ?_, hn, he, ?_, ?_, ho⟩⟩
  · intro x i
    have h := hp x i
    simp_rw [← ht x] at h
    rw [sub_sum (fun t => leaf t = x) (fun t => if terminal t = i then l t else 0)] at h
    simpa only [push, Prod.mk.injEq, ite_and] using h
  · intro x q
    rw [hq]
    exact hr x q
  · intro x
    simpa only [hq] using hi x

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-! # Placing bases and their adaptive leaves on the common host -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing

open Classical Finset

variable {V : Type} {h : ℕ}

def baseSite (base : V → ℕ) (hb : ∀ v, base v ≤ h) (z : Σ v, Cell (base v)) : Site V h :=
  (z.1, ⟨⟨base z.1, Nat.lt_succ_of_le (hb z.1)⟩, z.2⟩)

theorem baseSite_injective (base : V → ℕ) (hb : ∀ v, base v ≤ h) :
    Function.Injective (baseSite base hb) := by
  rintro ⟨v, x⟩ ⟨w, y⟩ he
  have hv : v = w := congrArg Prod.fst he
  subst w
  have : x = y := by simpa [baseSite] using he
  subst y
  rfl

abbrev Link {A : Type} (base : V → ℕ) (ends : A → Bool → V) :=
  Σ c, Cell (contactDepth base ends c)

abbrev outLeaf {A : Type} (base : V → ℕ) (ends : A → Bool → V) (hb : ∀ v, base v ≤ h)
    (z : Link base ends) (t : Bool) := baseSite base hb (contactEnd base ends z t)

abbrev Slots {A : Type} (base : V → ℕ) (ends : A → Bool → V) (hb : ∀ v, base v ≤ h)
    (capacity : A → ℝ) (Y : ℕ) := Port (outLeaf base ends hb) (fun z => capacity z.1) Y

def prefixSite (base : V → ℕ) (hb : ∀ v, base v ≤ h)
    (π : Equiv.Perm (Cell h)) (x : V × Cell h) : Σ v, Cell (base v) :=
  ⟨x.1, ancestor (hb x.1) (π x.2)⟩

variable (M : V → (i : ℕ) → Cell i → Prop) (π : Equiv.Perm (Cell h))

def leafSite (x : V × Cell h) : Site V h :=
  (x.1, ⟨⟨leafDepth (M x.1) (π x.2), Nat.lt_succ_of_le (leafDepth_le _ _)⟩,
    ancestor (leafDepth_le (M x.1) (π x.2)) (π x.2)⟩)

theorem leafSite_contains (x : V × Cell h) : (leafSite M π x).contains (π x.2) := rfl

private theorem site_ext (p q : Site V h) (hv : p.1 = q.1)
    (hc : (⟨p.depth, p.2.2⟩ : Σ i, Cell i) = ⟨q.depth, q.2.2⟩) : p = q := by
  obtain ⟨u, ⟨⟨i, hi⟩, x⟩⟩ := p
  obtain ⟨v, ⟨⟨j, hj⟩, y⟩⟩ := q
  cases hv
  cases hc
  rfl

theorem leafSite_prefix (base : V → ℕ) (hb : ∀ v, base v ≤ h) (p : V × Cell h)
    (hl : Leaf (M p.1) (base p.1) (ancestor (hb p.1) (π p.2))) :
    leafSite M π p = baseSite base hb (prefixSite base hb π p) := by
  exact site_ext _ _ rfl ((leafAt_eq_iff (M p.1) _ _ hl).mpr rfl)

/-- Slots in the common host that are not used in this group have zero load. -/
theorem leafSite_mass [Fintype V] (l : V → Cell h → ℝ)
    (hm : ∀ v x, leafAt (M v) (π x) ∈ leaves (M v) h)
    (hl : ∀ v c, c ∈ leaves (M v) h →
      (∑ x, if leafAt (M v) (π x) = c then l v x else 0) ≤ 2) (p : Site V h) :
    push (leafSite M π) (Function.uncurry l) p ≤ 2 := by
  let c : Σ i, Cell i := ⟨p.depth, p.2.2⟩
  have he x : leafSite M π (p.1, x) = p ↔ leafAt (M p.1) (π x) = c := by
    refine ⟨fun e => ?_, fun h => site_ext _ _ rfl h⟩
    exact congrArg (fun q : Site V h => (⟨q.depth, q.2.2⟩ : Σ i, Cell i)) e
  unfold push
  rw [Fintype.sum_prod_type, sum_eq_single p.1]
  · simp only [he, Function.uncurry_apply_pair]
    by_cases hc : c ∈ leaves (M p.1) h
    · exact hl p.1 c hc
    · have hn x : leafAt (M p.1) (π x) ≠ c := fun eq => hc (eq ▸ hm _ x)
      simp [hn]
  · intro v _ hv
    have hn x : leafSite M π (v, x) ≠ p := fun eq => hv (congrArg Prod.fst eq)
    simp [hn]
  · simp

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# Uniform reservations across groups

Choose output terminal numbers using only the relative contact address.
At any given absolute base the relative slot map is injective, even
though all groups share the same terminal numbers.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

variable {V A : Type} {h Y : ℕ} {base : V → ℕ} {ends : A → Bool → V}
  {hb : ∀ v, base v ≤ h} {cap : A → ℝ}

theorem drop_contact (a : ℕ) (hb : ∀ v, base v ≤ h) (z : Link base ends) (t : Bool) :
    Site.drop a (outLeaf base ends hb z t) =
      outLeaf (relBase a base) ends (relHi a hb) (dropContact a z) t := rfl

/-- Local slot numbers are preserved under removal of the group prefix. -/
def dropSlot (a : ℕ) (lo : ∀ v, a ≤ base v) (x : Site V h) :
    Slots base ends hb cap Y x ↪ Slots (relBase a base) ends (relHi a hb) cap Y (x.drop a) where
  toFun p := ⟨⟨(dropContact a p.1.val.1, p.1.val.2),
    (drop_contact a hb _ _).symm.trans (congrArg (Site.drop a) p.1.property)⟩, p.2⟩
  inj' := by
    rintro ⟨⟨⟨e, t⟩, he⟩, i⟩ ⟨⟨⟨f, s⟩, hf⟩, j⟩ eq
    obtain ⟨hz, hij⟩ := Sigma.mk.inj eq
    obtain ⟨hr, rfl⟩ := Prod.mk.inj (congrArg Subtype.val hz)
    have : e = f := dropContact_inj a lo t hr (baseSite_injective _ _ (he.trans hf.symm))
    subst f
    cases eq_of_heq hij
    rfl

def liftSlots (a : ℕ) (lo : ∀ v, a ≤ base v)
    (o : ∀ x, Slots (relBase a base) ends (relHi a hb) cap Y x ↪ Fin Y)
    (x : Site V h) : Slots base ends hb cap Y x ↪ Fin Y :=
  (dropSlot a lo x).trans (o (x.drop a))

private def toBaseContact (v : V) (z : Cell (base v)) :
    Slots base ends hb cap Y (baseSite base hb ⟨v, z⟩) ↪
      Σ e : BaseContact base ends v z, Fin ⌈cap e.val.1 * Y / 8⌉₊ where
  toFun p := ⟨⟨⟨p.1.val.1.1, p.1.val.2, p.1.val.1.2⟩, baseSite_injective _ _ p.1.property⟩, p.2⟩
  inj' := by
    rintro ⟨⟨⟨⟨c, b⟩, t⟩, he⟩, i⟩ ⟨⟨⟨⟨d, w⟩, s⟩, hf⟩, j⟩ eq
    obtain ⟨hz, hij⟩ := Sigma.mk.inj eq
    obtain ⟨rfl, hts⟩ := Sigma.mk.inj (congrArg Subtype.val hz)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq hts)
    cases eq_of_heq hij
    rfl

variable [Fintype A] (base : V → ℕ) (ends : A → Bool → V) (hb : ∀ v, base v ≤ h)
  (s : ℕ) (D : ℝ) (hD : 0 < D) (y : A → ℝ) (hy : ∀ c, 0 ≤ y c)
  (gap : ∀ c t, contactDepth base ends c ≤ base (ends c t) + s)
  (degree : ∀ v, (∑ c, ∑ t : Bool, if ends c t = v then (1 : ℝ) else 0) ≤ D)
  (mass : ∀ v, (∑ c, ∑ t : Bool, if ends c t = v then y c else 0) ≤ (2 : ℝ) ^ (base v))
  (enough : 4 * (D * (2 : ℝ) ^ s) ≤ Y)

include hD hy gap degree mass enough

theorem slots_exist (x : Site V h) :
    let capacity := fun c => y c / (2 : ℝ) ^ (contactDepth base ends c) + 1 / (D * (2 : ℝ) ^ s)
    Nonempty (Slots base ends hb capacity Y x ↪ Fin Y) := by
  intro capacity
  by_cases h : ∃ z, baseSite base hb z = x
  · obtain ⟨⟨v, z⟩, rfl⟩ := h
    obtain ⟨f⟩ := reserve_base base ends v z s D hD y hy (fun c t e => e ▸ gap c t)
      (degree v) (mass v) enough
    exact ⟨(toBaseContact v z).trans f⟩
  · have : IsEmpty (Slots base ends hb capacity Y x) := ⟨fun p => h ⟨_, p.1.property⟩⟩
    exact ⟨⟨isEmptyElim, isEmptyElim⟩⟩

theorem relative_slots (a : ℕ) (lo : ∀ v, a ≤ base v) (x : Site V (h - a)) :
    let capacity := fun c => y c / (2 : ℝ) ^ (contactDepth base ends c) + 1 / (D * (2 : ℝ) ^ s)
    Nonempty (Slots (relBase a base) ends (relHi a hb) capacity Y x ↪ Fin Y) := by
  intro capacity
  let m := fun c => y c / (2 : ℝ) ^ a
  have hg c t : contactDepth (relBase a base) ends c ≤ relBase a base (ends c t) + s := by
    rw [relDepth, relBase]
    have := gap c t
    omega
  have hm v : (∑ c, ∑ t : Bool, if ends c t = v then m c else 0) ≤
      (2 : ℝ) ^ (relBase a base v) := by
    have hx := div_le_div_of_nonneg_right (mass v) (show 0 ≤ (2 : ℝ) ^ a by positivity)
    simpa only [m, zero_mul, relBase, pow_sub₀ (2 : ℝ) (by norm_num) (lo v), div_eq_mul_inv,
      sum_mul, ite_mul] using hx
  have eqn : capacity = fun c =>
      m c / (2 : ℝ) ^ (contactDepth (relBase a base) ends c) + 1 / (D * (2 : ℝ) ^ s) := by
    funext c
    have hc := (lo _).trans (le_contactDepth base ends c false)
    unfold capacity m
    rw [div_div, ← pow_add, relDepth, Nat.add_sub_of_le hc]
  rw [eqn]
  exact slots_exist (relBase a base) ends (relHi a hb) s D hD m (fun c => div_nonneg (hy c)
    (by positivity)) hg degree hm enough x

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# Shared direct links on the reset host

An output terminal used by a good contact has a unique peer. The
involution depends only on the reservations, and pairs the same
relative terminals in all groups when the reservations are lifted.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing

open scoped Classical

variable {P U X W : Type} {outLeaf : W → Bool → X} {cap : W → ℝ} {Y w : ℕ}
  (out : ∀ x, Port outLeaf cap Y x ↪ Fin Y)

private abbrev Socket (cap : W → ℝ) (Y : ℕ) := (Σ c, Fin ⌈cap c * Y / 8⌉₊) × Bool

private def socket {x : X} (p : Port outLeaf cap Y x) : Socket cap Y :=
  (⟨p.1.val.1, p.2⟩, p.1.val.2)

private def attach (p : Socket cap Y) : X × Fin Y :=
  (outLeaf p.1.1 p.2, out _ ⟨⟨(p.1.1, p.2), rfl⟩, p.1.2⟩)

private theorem attach_socket {x : X} (p : Port outLeaf cap Y x) :
    attach out (socket p) = (x, out x p) := by
  rcases p with ⟨⟨⟨c, t⟩, rfl⟩, i⟩
  rfl

private theorem attach_inj : Function.Injective (attach out) := by
  have key {x y : X} (p : Port outLeaf cap Y x) (q : Port outLeaf cap Y y)
      (h : (x, out x p) = (y, out y q)) : socket p = socket q := by
    obtain ⟨rfl, he⟩ := Prod.mk.inj h
    rw [(out x).injective he]
  intro p q h
  exact key _ _ h

/-- This involution fixes unused terminals. -/
def peer (z : X × Fin Y) : X × Fin Y :=
  if h : ∃ p, attach out p = z then attach out (h.choose.1, !h.choose.2) else z

private theorem peer_attach (p : Socket cap Y) :
    peer out (attach out p) = attach out (p.1, !p.2) := by
  have h : ∃ q, attach out q = attach out p := ⟨p, rfl⟩
  rw [peer, dif_pos h, attach_inj out h.choose_spec]

theorem peer_involutive : Function.Involutive (peer out) := by
  intro z
  by_cases h : ∃ p, attach out p = z
  · obtain ⟨p, rfl⟩ := h
    rw [peer_attach, peer_attach, Bool.not_not]
  · have he : peer out z = z := dif_neg h
    rw [he, he]

namespace Delivery
variable [Fintype P] {leaf : P → X} {point : U → Bool → P} {good : U → Prop}
  {edge : U → W} {out} {l : P → ℝ} {u : ℝ}
  (d : Delivery leaf point good edge outLeaf cap Y w out l u)

def plug (q : {i // good i}) (t : Bool) : X × Fin Y :=
  (leaf (point q.val t), out _ (portOf leaf point good edge outLeaf cap Y d.agree d.slot
    ⟨(q, t), rfl⟩))

private theorem plug_eq (q : {i // good i}) (t : Bool) :
    d.plug q t = attach out (⟨edge q.val, d.slot q⟩, t) :=
  (attach_socket out (portOf leaf point good edge outLeaf cap Y d.agree d.slot
    ⟨(q, t), rfl⟩)).symm

theorem peer_link (q : {i // good i}) (t : Bool) :
    peer out (d.plug q t) = d.plug q (!t) := by rw [plug_eq, peer_attach, plug_eq]

end Delivery

variable {V A : Type} {h a : ℕ} {base : V → ℕ} {ends : A → Bool → V}
  {hb : ∀ v, base v ≤ h} {capacity : A → ℝ} {lo : ∀ v, a ≤ base v}
  {o : ∀ x, Slots (relBase a base) ends (relHi a hb) capacity Y x ↪ Fin Y}
  [Fintype P] {leaf : P → Site V h} {point : U → Bool → P} {good : U → Prop}
  {edge : U → Link base ends} {l : P → ℝ} {u : ℝ}

theorem Delivery.peer_relative
    (d : Delivery leaf point good edge (Packing.outLeaf base ends hb) (fun z => capacity z.1)
      Y w (liftSlots a lo o) l u) (q : {i // good i}) (t : Bool) :
    peer o (Prod.map (Site.drop a) id (d.plug q t)) =
      Prod.map (Site.drop a) id (d.plug q (!t)) := by
  have he (t : Bool) : Prod.map (Site.drop a) id (d.plug q t) =
      attach o (⟨dropContact a (edge q.val), d.slot q⟩, t) := by
    let p := portOf leaf point good edge _ (fun z => capacity z.1) Y d.agree d.slot ⟨(q, t), rfl⟩
    exact (attach_socket o (dropSlot a lo _ p)).symm
  rw [he, peer_attach, he]

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Packing.BadBases -/
section
/-!
# Propagating dyadic splits across a host

An edge with delay `d` moves a split up `2*d` levels. To bound all
propagated marks we sum a geometric majorant over neighbours. This
counts paths with multiplicity and needs no choice of shortest paths.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset

variable {V : Type}

inductive Spread (E : V → Finset V) (d : V → V → ℕ) (M : V → (i : ℕ) → Cell i → Prop) :
    V → (i : ℕ) → Cell i → Prop
  | start {v i z} : M v i z → Spread E d M v i z
  | move {v u i} (h : u ∈ E v) (z : Cell (i + 2 * d v u)) :
      Spread E d M u (i + 2 * d v u) z →
      Spread E d M v i (ancestor (Nat.le_add_right i _) z)

variable {E : V → Finset V} {d : V → V → ℕ} {M : V → (i : ℕ) → Cell i → Prop}

theorem Spread.depth {v i z h} (hz : Spread E d M v i z)
    (bound : ∀ v i z, M v i z → i < h) : i < h := by
  induction hz with
  | start hz => exact bound _ _ _ hz
  | move _ _ _ ih => omega

theorem Spread.up {v i z} (hz : Spread E d M v i z)
    (up : ∀ v i z, M v i z → ∀ j (h : j ≤ i), M v j (ancestor h z)) :
    ∀ j (h : j ≤ i), Spread E d M v j (ancestor h z) := by
  induction hz with
  | start hz => exact fun j h => .start (up _ _ _ hz j h)
  | @move v u i hv z _ ih =>
    intro j h
    exact .move hv (ancestor (Nat.add_le_add_right h (2 * d v u)) z)
      (ih _ (Nat.add_le_add_right h _))

noncomputable section
open Classical

def count (M : V → (i : ℕ) → Cell i → Prop) (v : V) (i : ℕ) : ℝ :=
  ∑ z : Cell i, if M v i z then 1 else 0

private theorem from_move {v i z} (hz : Spread E d M v i z) :
    M v i z ∨ ∃ u ∈ E v, ∃ c : Cell (i + 2 * d v u),
      Spread E d M u _ c ∧ ancestor (Nat.le_add_right i _) c = z := by
  cases hz with
  | start hx => exact .inl hx
  | move e c hx => exact .inr ⟨_, e, c, hx, rfl⟩

theorem count_move (v : V) (i : ℕ) :
    count (Spread E d M) v i ≤ count M v i + ∑ u ∈ E v, count (Spread E d M) u (i + 2 * d v u) := by
  let f (u : V) (c : Cell (i + 2 * d v u)) (z : Cell i) : ℝ :=
    if ancestor (Nat.le_add_right i _) c = z then (if Spread E d M u _ c then 1 else 0) else 0
  have hf (u : V) (c : Cell (i + 2 * d v u)) (z : Cell i) : 0 ≤ f u c z := by unfold f; positivity
  have point (z : Cell i) :
      (if Spread E d M v i z then (1 : ℝ) else 0) ≤
        (if M v i z then 1 else 0) + ∑ u ∈ E v, ∑ c, f u c z := by
    have h₀ : 0 ≤ ∑ u ∈ E v, ∑ c, f u c z := sum_nonneg fun u _ => sum_nonneg fun c _ => hf u c z
    by_cases h : Spread E d M v i z
    · rw [if_pos h]
      rcases from_move h with hz | ⟨u, hu, c, hc, he⟩
      · rw [if_pos hz]; linarith
      · calc
          1 = f u c z := by simp [f, he, hc]
          _ ≤ ∑ c, f u c z := single_le_sum (fun a _ => hf u a z) (mem_univ c)
          _ ≤ ∑ u ∈ E v, ∑ c, f u c z :=
            single_le_sum (f := fun u => ∑ c, f u c z) (fun u _ => sum_nonneg fun c _ => hf u c z) hu
          _ ≤ _ := le_add_of_nonneg_left (by positivity)
    · rw [if_neg h]; positivity
  unfold count
  refine (sum_le_sum (fun z (_ : z ∈ univ) => point z)).trans_eq ?_
  rw [sum_add_distrib, sum_comm]
  congr 1
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  simp [f]

private def envelope (E : V → Finset V) (d : V → V → ℕ) (x : V → ℝ) : ℕ → V → ℝ
  | 0, _ => 0
  | j + 1, v => x v + ∑ u ∈ E v, envelope E d x j u / 2 ^ (d v u)

private theorem positive {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (j : ℕ) (v : V) :
    0 ≤ envelope E d x j v := by
  induction j generalizing v with
  | zero => exact le_rfl
  | succ j ih => exact add_nonneg (hx v) (sum_nonneg fun u _ => div_nonneg (ih u) (by positivity))

private theorem mass [Fintype V] {x : V → ℝ} (hx : ∀ v, 0 ≤ x v)
    (hs : ∀ u, ∑ v, (if u ∈ E v then 1 / (2 : ℝ) ^ (d v u) else 0) ≤ 1 / 2) (j : ℕ) :
    ∑ v, envelope E d x j v ≤ 2 * ∑ v, x v := by
  induction j with
  | zero => simp only [envelope, sum_const_zero]; exact mul_nonneg (by norm_num) (sum_nonneg fun v _ => hx v)
  | succ j ih =>
    let Y := envelope E d x j
    have h (v : V) : (∑ u ∈ E v, Y u / (2 : ℝ) ^ (d v u)) =
        ∑ u, (if u ∈ E v then 1 / (2 : ℝ) ^ (d v u) else 0) * Y u := by
      simp [ite_mul, div_eq_mul_inv, mul_comm]
    change (∑ v, (x v + ∑ u ∈ E v, Y u / 2 ^ (d v u))) ≤ _
    simp_rw [sum_add_distrib, h]
    rw [sum_comm]
    simp_rw [← sum_mul]
    have hb : (∑ u, (∑ v, if u ∈ E v then 1 / (2 : ℝ) ^ (d v u) else 0) * Y u) ≤
        ∑ u, (1 / 2 : ℝ) * Y u :=
      sum_le_sum (fun u _ => mul_le_mul_of_nonneg_right (hs u) (positive hx j u))
    rw [← mul_sum] at hb
    change (∑ v, Y v) ≤ _ at ih
    linarith

private theorem majorize {P : Type} [Fintype P] {M : P → V → (i : ℕ) → Cell i → Prop}
    {h : ℕ} {x : V → ℝ} (hx : ∀ v, 0 ≤ x v)
    (hd : ∀ v u, u ∈ E v → 0 < d v u) (hm : ∀ p v i z, M p v i z → i < h)
    (he : ∀ v i, ∑ p, count (M p) v i ≤ (Fintype.card P : ℝ) * 2 * (x v) ^ 2 / (2 : ℝ) ^ i)
    (j i : ℕ) (hij : h ≤ i + j) (v : V) :
    ∑ p, count (Spread E d (M p)) v i ≤
      (Fintype.card P : ℝ) * 2 * (envelope E d x j v) ^ 2 / (2 : ℝ) ^ i := by
  induction j generalizing i v with
  | zero =>
    have no (p : P) (z : Cell i) : ¬Spread E d (M p) v i z :=
      fun hz => by have := hz.depth (hm p); omega
    simp [count, no, envelope]
  | succ j ih =>
    let C := (Fintype.card P : ℝ) * 2 / (2 : ℝ) ^ i
    let y := fun u => envelope E d x j u / (2 : ℝ) ^ (d v u)
    let Y := envelope E d x (j + 1) v
    have hy (u : V) : 0 ≤ y u := div_nonneg (positive hx j u) (by positivity)
    have hsum : 0 ≤ ∑ u ∈ E v, y u := sum_nonneg fun u _ => hy u
    have hdirect : (∑ p, count (M p) v i) ≤ C * Y * x v := calc
      _ ≤ (Fintype.card P : ℝ) * 2 * (x v) ^ 2 / (2 : ℝ) ^ i := he _ _
      _ = C * x v * x v := by unfold C; ring
      _ ≤ _ := by
        have : x v ≤ Y := le_add_of_nonneg_right hsum
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by unfold C; positivity)) (hx v)
    have hedge (u : V) (hu : u ∈ E v) :
        (∑ p, count (Spread E d (M p)) u (i + 2 * d v u)) ≤ C * Y * y u := calc
      _ ≤ (Fintype.card P : ℝ) * 2 * (envelope E d x j u) ^ 2 / (2 : ℝ) ^ (i + 2 * d v u) :=
        ih _ (by have := hd v u hu; omega) u
      _ = C * y u * y u := by
        unfold C y
        rw [pow_add, mul_comm 2 (d v u), pow_mul]
        ring
      _ ≤ _ := by
        have hle : y u ≤ Y := (single_le_sum (fun a _ => hy a) hu).trans (le_add_of_nonneg_left (hx v))
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by unfold C; positivity)) (hy u)
    calc
      _ ≤ ∑ p, (count (M p) v i + ∑ u ∈ E v, count (Spread E d (M p)) u (i + 2 * d v u)) :=
        sum_le_sum fun p _ => count_move v i
      _ ≤ C * Y * x v + ∑ u ∈ E v, C * Y * y u := by
        rw [sum_add_distrib, sum_comm]; exact add_le_add hdirect (sum_le_sum hedge)
      _ = _ := by
        rw [← mul_sum, ← mul_add]
        change C * Y * Y = _
        unfold C Y; ring

-- A telescoping bound switches from the number of cells to the
-- collision estimate as the cell count passes the load envelope.
private def reserve (x t : ℝ) := if t ≤ x then 8 * x - t else 4 * x ^ 2 / t

private theorem spend {x t : ℝ} (ht : 0 < t) :
    min t (2 * x ^ 2 / t) + reserve x (2 * t) ≤ reserve x t := by
  by_cases h : t ≤ x
  · have hu := min_le_left t (2 * x ^ 2 / t)
    by_cases h' : 2 * t ≤ x
    · simp only [reserve, if_pos h, if_pos h']; linarith
    · have : 4 * x ^ 2 / (2 * t) ≤ 4 * x := by
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith
      simp only [reserve, if_pos h, if_neg h']; linarith
  · have hu := min_le_right t (2 * x ^ 2 / t)
    have h' : ¬ 2 * t ≤ x := by linarith
    simp only [reserve, if_neg h, if_neg h']
    calc
      _ ≤ 2 * x ^ 2 / t + 4 * x ^ 2 / (2 * t) := add_le_add_left hu _
      _ = _ := by ring

private theorem dyadic {x : ℝ} (hx : 0 ≤ x) (h : ℕ) :
    ∑ i ∈ range h, min ((2 : ℝ) ^ i) (2 * x ^ 2 / 2 ^ i) ≤ 8 * x := by
  have hi (i : ℕ) :
      min ((2 : ℝ) ^ i) (2 * x ^ 2 / 2 ^ i) ≤ reserve x (2 ^ i) - reserve x (2 ^ (i + 1)) := by
    rw [le_sub_iff_add_le, pow_succ' (2 : ℝ) i]
    exact spend (x := x) (t := (2 : ℝ) ^ i) (by positivity)
  have hlast : 0 ≤ reserve x (2 ^ h) := by
    unfold reserve
    split <;> first | positivity | linarith
  have hfirst : reserve x 1 ≤ 8 * x := by
    unfold reserve
    split <;> nlinarith
  calc
    _ ≤ ∑ i ∈ range h, (reserve x (2 ^ i) - reserve x (2 ^ (i + 1))) :=
      sum_le_sum (fun i _ => hi i)
    _ = reserve x 1 - reserve x (2 ^ h) := by
      simpa using sum_range_sub' (fun i => reserve x (2 ^ i)) h
    _ ≤ _ := by linarith

/-- A column-sum bound on the delay weights gives an absolute constant,
independent of the number of neighbours and the number of levels. -/
theorem spread_bound {P : Type} [Fintype V] [Fintype P]
    (E : V → Finset V) (d : V → V → ℕ)
    (M : P → V → (i : ℕ) → Cell i → Prop) (x : V → ℝ) (h : ℕ)
    (hx : ∀ v, 0 ≤ x v) (hd : ∀ v u, u ∈ E v → 0 < d v u)
    (hs : ∀ u, ∑ v, (if u ∈ E v then 1 / (2 : ℝ) ^ (d v u) else 0) ≤ 1 / 2)
    (hm : ∀ p v i z, M p v i z → i < h)
    (he : ∀ v i, ∑ p, ∑ z : Cell i, (if M p v i z then (1 : ℝ) else 0) ≤
      (Fintype.card P : ℝ) * 2 * (x v) ^ 2 / (2 : ℝ) ^ i) :
    ∑ p, ∑ v, ∑ i ∈ range h, ∑ z : Cell i, (if Spread E d (M p) v i z then (1 : ℝ) else 0)
      ≤ (Fintype.card P : ℝ) * 16*∑ v, x v := by
  let Y := envelope E d x h
  let N : ℝ := Fintype.card P
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have depth (v : V) (i : ℕ) :
      ∑ p, count (Spread E d (M p)) v i ≤ N * min (2 ^ i) (2 * (Y v) ^ 2 / 2 ^ i) := by
    rw [mul_min_of_nonneg _ _ hN]
    apply le_min
    · calc
        _ ≤ ∑ _p : P, ∑ _z : Cell i, (1 : ℝ) :=
          sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split <;> norm_num
        _ = _ := by simp [N, Cell]
    · calc
        _ ≤ N * 2 * (Y v) ^ 2 / (2 : ℝ) ^ i := majorize hx hd hm he h i (by omega) v
        _ = _ := by ring
  have vertex (v : V) : (∑ p, ∑ i ∈ range h, count (Spread E d (M p)) v i) ≤ N * (8 * Y v) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ i ∈ range h, N * min (2 ^ i) (2 * (Y v) ^ 2 / 2 ^ i) := sum_le_sum fun i _ => depth v i
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (dyadic (positive hx h v) h) hN
  rw [sum_comm]
  calc
    _ ≤ ∑ v, N * (8 * Y v) := sum_le_sum fun v _ => vertex v
    _ ≤ N * (8 * (2 * ∑ v, x v)) := by
      rw [← mul_sum, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mass hx hs h) (by norm_num)) hN
    _ = _ := by unfold N; ring

end
end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# Propagation through fixed bases

Weight the count of splits by the depth below each vertex's base. Moving
a mark across an edge of length `16 * d` costs at least `8 * d` levels
relative to the respective bases, and thus a factor of at least `2 ^ d`.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

private theorem shift_le (f : ℕ → ℝ) (n a : ℕ) (hf : ∀ j, 0 ≤ f j)
    (hz : ∀ j, n ≤ j → f j = 0) :
    ∑ j ∈ range n, f (a + j) ≤ ∑ j ∈ range n, f j := by
  calc
    _ ≤ ∑ j ∈ range (a + n), f j := by
      rw [sum_range_add]
      exact le_add_of_nonneg_left (sum_nonneg fun j _ => hf j)
    _ = _ := by
      rw [add_comm a n, sum_range_add, add_eq_left]
      exact sum_eq_zero fun j _ => hz _ (Nat.le_add_right _ _)

private def weight (j : ℕ) : ℝ := 2 ^ ((j + 7) / 8)

private theorem edge_shift (f : ℕ → ℝ) (n a b d : ℕ)
    (hf : ∀ j, 0 ≤ f j) (hz : ∀ j, n ≤ j → f j = 0) (hab : b ≤ a + 8 * d) :
    ∑ j ∈ range n, weight j * f (a + j + 2 * (8 * d)) ≤
      1 / (2 : ℝ) ^ d * (∑ j ∈ range n, weight j * f (b + j)) := by
  let r := a + 16 * d - b
  have hr : 8 * d ≤ r := by unfold r; omega
  have hw (j : ℕ) : weight j ≤ 1 / (2 : ℝ) ^ d * weight (r + j) := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    unfold weight
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ 1 / (2 : ℝ) ^ d * (∑ j ∈ range n, weight (r + j) * f (b + (r + j))) := by
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      rw [show a + j + 2 * (8 * d) = b + (r + j) by unfold r; omega, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hw j) (hf _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (shift_le (fun j => weight j * f (b + j)) n r
      (fun j => mul_nonneg (by unfold weight; positivity) (hf _))
      (fun j hj => by rw [hz (b + j) (by omega), mul_zero])) (by positivity)

variable {V : Type} [Fintype V]

private theorem incoming (E : V → Finset V) (d : V → V → ℕ)
    (budget : ∀ u, ∑ v, (if u ∈ E v then 1 / (2 : ℝ) ^ (d v u) else 0) ≤ 1 / 2)
    (y : V → ℝ) (hy : ∀ u, 0 ≤ y u) :
    (∑ v, ∑ u ∈ E v, 1 / (2 : ℝ) ^ (d v u) * y u) ≤ (1 / 2 : ℝ) * ∑ u, y u := by
  have expand (v : V) : (∑ u ∈ E v, 1 / (2 : ℝ) ^ (d v u) * y u) =
      ∑ u, (if u ∈ E v then 1 / (2 : ℝ) ^ (d v u) else 0) * y u := by simp [ite_mul]
  simp_rw [expand]
  rw [sum_comm, mul_sum]
  simp_rw [← sum_mul]
  exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (budget u) (hy u)

/-- Choose base depths from the total normalized loads, before mixing.
In a minimal feasible choice each depth is tight either locally or
along an edge. The incoming weight bound pays for all tight edges. -/
theorem choose_bases (E : V → Finset V) (d : V → V → ℕ)
    (budget : ∀ u, ∑ v, (if u ∈ E v then 1 / (2 : ℝ) ^ (d v u) else 0) ≤ 1 / 2)
    (a b : ℕ) (hab : a ≤ b) (t : V → ℝ) (ht : ∀ v, 0 ≤ t v ∧ t v ≤ (2 : ℝ) ^ b) :
    ∃ base : V → ℕ, (∀ v, a ≤ base v ∧ base v ≤ b ∧ t v ≤ (2 : ℝ) ^ (base v)) ∧
      (∀ v u, u ∈ E v → base u ≤ base v + 8 * d v u) ∧
      (∑ v, (2 : ℝ) ^ (base v)) ≤ 2 * Fintype.card V * (2 : ℝ) ^ a + 4 * (∑ v, t v) := by
  let good (c : V → ℕ) := (∀ v, a ≤ c v ∧ c v ≤ b ∧ t v ≤ (2 : ℝ) ^ (c v)) ∧
    ∀ v u, u ∈ E v → c u ≤ c v + 8 * d v u
  have hex : ∃ n, ∃ c, good c ∧ (∑ v, c v) = n := by
    refine ⟨_, fun _ => b, ⟨fun v => ⟨hab, le_rfl, (ht v).2⟩, ?_⟩, rfl⟩
    exact fun _ _ _ => Nat.le_add_right _ _
  obtain ⟨c, ⟨hc, hadj⟩, hmin⟩ := Nat.find_spec hex
  have tight (v : V) : c v = a ∨ (2 : ℝ) ^ (c v - 1) < t v ∨
      ∃ u ∈ E v, c u = c v + 8 * d v u := by
    by_contra! bad
    obtain ⟨hneq, hsmall, hslack⟩ := bad
    have ha := (hc v).1
    let c' (u : V) := if u = v then c v - 1 else c u
    have hle (u : V) : c' u ≤ c u := by
      by_cases he : u = v <;> simp [c', he]
    have hv : c' v = c v - 1 := if_pos rfl
    have ok : good c' := by
      constructor
      · intro u
        by_cases he : u = v
        · subst u; rw [hv]
          exact ⟨by omega, (Nat.sub_le _ _).trans (hc v).2.1, hsmall⟩
        · simpa only [c', if_neg he] using hc u
      · intro w u hu
        refine (hle u).trans ?_
        by_cases he : w = v
        · subst w
          have := hadj v u hu
          have := hslack u hu
          rw [hv]
          omega
        · simpa only [c', if_neg he] using hadj w u hu
    have hlt : (∑ u, c' u) < ∑ u, c u :=
      sum_lt_sum (fun u _ => hle u) ⟨v, mem_univ v, by rw [hv]; omega⟩
    exact Nat.find_min hex (hlt.trans_eq hmin) ⟨c', ok, rfl⟩
  refine ⟨c, hc, hadj, ?_⟩
  have step (v : V) : (2 : ℝ) ^ (c v) ≤
      (2 : ℝ) ^ a + 2 * t v + ∑ u ∈ E v, 1 / (2 : ℝ) ^ (d v u) * (2 : ℝ) ^ (c u) := by
    have ht' := (ht v).1
    have hf (u : V) : 0 ≤ 1 / (2 : ℝ) ^ (d v u) * (2 : ℝ) ^ (c u) := by positivity
    have hsum := sum_nonneg (fun u (_ : u ∈ E v) => hf u)
    rcases tight v with ha | ht'' | ⟨u, hu, had⟩
    · rw [ha]; linarith
    · have hp : (2 : ℝ) ^ (c v) ≤ (2 : ℝ) ^ (c v - 1) * 2 := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show 0 ≤ (2 : ℝ) ^ a by positivity]
    · refine (le_add_of_nonneg_left (by positivity)).trans' ?_
      calc
        _ ≤ 1 / (2 : ℝ) ^ (d v u) * (2 : ℝ) ^ (c u) := by
          rw [one_div_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ ∑ u ∈ E v, 1 / (2 : ℝ) ^ (d v u) * (2 : ℝ) ^ (c u) :=
          single_le_sum (fun u _ => hf u) hu
  have hstep := sum_le_sum (fun v (_ : v ∈ univ) => step v)
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at hstep
  have hedge := incoming E d budget (fun v => (2 : ℝ) ^ (c v)) (fun _ => by positivity)
  linarith

/-- Bound the number of base cells forced to split by the weighted initial
marks within all bases. The constant is independent of the host degree. -/
theorem base_splits (E : V → Finset V) (d : V → V → ℕ)
    (M : V → (i : ℕ) → Cell i → Prop) (base : V → ℕ) (h : ℕ)
    (drop : ∀ v u, u ∈ E v → base u ≤ base v + 8 * d v u)
    (budget : ∀ u, ∑ v, (if u ∈ E v then 1 / (2 : ℝ) ^ (d v u) else 0) ≤ 1 / 2)
    (cut : ∀ v i z, M v i z → i < h + 1) :
    (∑ v, ∑ z, if Spread E (fun v u => 8 * d v u) M v (base v) z then (1 : ℝ) else 0) ≤
      ∑ v, ∑ j ∈ range (h + 1), 2 * (2 : ℝ) ^ ((j + 7) / 8) *
        (∑ z, if M v (base v + j) z then (1 : ℝ) else 0) := by
  let S := Spread E (fun v u => 8 * d v u) M
  let W (N : V → (i : ℕ) → Cell i → Prop) (v : V) :=
    ∑ j ∈ range (h + 1), weight j * count N v (base v + j)
  have hw (j : ℕ) : 0 ≤ weight j := by unfold weight; positivity
  have pos (v : V) (i : ℕ) : 0 ≤ count S v i := sum_nonneg fun _ _ => by positivity
  have high (v : V) (i : ℕ) (hi : h + 1 ≤ i) : count S v i = 0 := by
    have not_marked (z : Cell i) : ¬S v i z := fun hz => hi.not_gt (hz.depth cut)
    simp [count, not_marked]
  have hp (v : V) : 0 ≤ W S v := sum_nonneg fun j _ => mul_nonneg (hw j) (pos _ _)
  have step (v : V) : W S v ≤ W M v + ∑ u ∈ E v, 1 / (2 : ℝ) ^ (d v u) * W S u := by
    calc
      _ ≤ ∑ j ∈ range (h + 1), weight j * (count M v (base v + j) +
          ∑ u ∈ E v, count S u (base v + j + 2 * (8 * d v u))) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (count_move _ _) (hw j)
      _ ≤ _ := by
        simp_rw [mul_add, sum_add_distrib, mul_sum]
        rw [sum_comm]
        exact add_le_add_right (sum_le_sum fun u hu =>
          edge_shift _ _ _ _ _ (pos u) (high u) (drop v u hu)) _
  have edge := incoming E d budget (W S) hp
  calc
    _ ≤ ∑ v, W S v := by
      apply sum_le_sum
      intro v _
      have := single_le_sum (s := range (h + 1))
        (fun j _ => mul_nonneg (hw j) (pos v (base v + j))) (mem_range.mpr (Nat.zero_lt_succ h))
      change count S v (base v) ≤ W S v
      simpa only [W, weight, Nat.zero_add, Nat.reduceDiv, pow_zero, one_mul, Nat.add_zero] using this
    _ ≤ 2 * ∑ v, W M v := by
      have := sum_le_sum (fun v (_ : v ∈ univ) => step v)
      rw [sum_add_distrib] at this
      linarith
    _ = _ := by simp only [W, weight, count, mul_sum, mul_assoc]

end OAI.LinearAlgebra.MatrixExponent.Packing
end

section
/-!
# Initial marks in the dyadic tree

A heavy cell carries more than one unit of normalized load. Since no
block carries more than half a unit, at least half a unit of ordered
cross products lies in this cell. Only pairwise collisions are needed
to bound the mean number of initial marks.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Packing

open scoped Classical
variable {h i j : ℕ}

/-- Load is normalized by the capacity of a colony. -/
def heavy (l : Cell h → ℝ) (π : Equiv.Perm (Cell h)) (i : ℕ) (z : Cell i) : Prop :=
  ∃ hi : i ≤ h, 1 < ∑ x, if ancestor hi (π x) = z then l x else 0

theorem heavy.ancestor {l : Cell h → ℝ} (hl : ∀ x, 0 ≤ l x) {π : Equiv.Perm (Cell h)}
    {z : Cell j} (hz : heavy l π j z) (hi : i ≤ j) : heavy l π i (ancestor hi z) := by
  obtain ⟨hj, hsum⟩ := hz
  refine ⟨hi.trans hj, hsum.trans_le (Finset.sum_le_sum fun x _ => ?_)⟩
  by_cases hx : Packing.ancestor hj (π x) = z
  · have : Packing.ancestor (hi.trans hj) (π x) = Packing.ancestor hi z :=
      congrArg (Packing.ancestor hi) hx
    simp [hx, this]
  · simp only [if_neg hx]
    split_ifs <;> first | exact hl _ | rfl

theorem heavy.lt {l : Cell h → ℝ} (hl : ∀ x, l x ≤ 1) {π : Equiv.Perm (Cell h)}
    {z : Cell i} (hz : heavy l π i z) : i < h := by
  obtain ⟨hi, hsum⟩ := hz
  refine lt_of_le_of_ne hi ?_
  rintro rfl
  simp only [ancestor_self, ← π.eq_symm_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
  exact (hl _).not_gt hsum

/-- If each block occupies at most a reciprocal power of two units, the
finest levels need no splits. -/
theorem heavy.depth {l : Cell h → ℝ} {π : Equiv.Perm (Cell h)} {z : Cell i} {k : ℕ}
    (hk : k ≤ h) (hl : ∀ x, l x ≤ 1 / (2 : ℝ) ^ k) (hz : heavy l π i z) :
    i < h - k := by
  obtain ⟨hi, hsum⟩ := hz
  by_contra! hd
  have hr : (2 : ℝ) ^ (h - i) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  apply hsum.not_ge
  calc
    _ ≤ ∑ x, (if Packing.ancestor hi (π x) = z then (1 : ℝ) else 0) * (1 / 2 ^ k) := by
      apply Finset.sum_le_sum
      intro x _
      split_ifs <;> simp only [one_mul, zero_mul, le_refl, hl]
    _ = (2 : ℝ) ^ (h - i) / 2 ^ k := by
      rw [← Finset.sum_mul, Equiv.sum_comp π (fun x => if Packing.ancestor hi x = z then (1 : ℝ) else 0),
        Finset.sum_boole, ← Fintype.card_subtype, card_prefix]
      simp [div_eq_mul_inv]
    _ ≤ 1 := (div_le_one (by positivity)).mpr hr

theorem heavy_bound {M : Type} [Fintype M] (l : Cell h → ℝ) (hl : ∀ x, 0 ≤ l x ∧ l x ≤ 1 / 2)
    (π : M → Equiv.Perm (Cell h)) (hπ : Mixes π) (i : ℕ) :
    (∑ m : M, ∑ z : Cell i, if heavy l (π m) i z then (1 : ℝ) else 0) ≤
      (Fintype.card M : ℝ) * 2 * (∑ x, l x) ^ 2 / (2 : ℝ) ^ i := by
  by_cases hi : i ≤ h
  swap
  · have hn m z : ¬ heavy l (π m) i z := fun h => hi h.choose
    simp only [hn, ite_false, Finset.sum_const_zero]
    positivity
  have hl₀ x := (hl x).1
  calc
    _ ≤ 2 * ∑ m, ∑ z, cross l (π m) i z := by
      simp only [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro m _
      apply Finset.sum_le_sum
      intro z _
      split_ifs with hz
      · have hb : 1 < load l (π m) i z := by simpa [load, hi] using hz.choose_spec
        unfold cross
        nlinarith [diagonal_le l (π m) i z hl]
      · exact mul_nonneg (by norm_num) (cross_nonneg l (π m) i hl₀ z)
    _ ≤ 2 * ((Fintype.card M : ℝ) * ((∑ x, l x) ^ 2 / (2 : ℝ) ^ i)) :=
      mul_le_mul_of_nonneg_left (cross_bound l i hπ hl₀ hi) (by norm_num)
    _ = _ := by ring

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# A fixed menu of mixers for every block length

The number of candidates is at most the block count. Repetitions and
unused entries are harmless because the election minimizes a score.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

private theorem menu_exists (h : ℕ) :
    ∃ π : Fin (2 ^ h) → (Cell h ≃ₗ[ZMod 2] Cell h),
      ∃ (P : Type) (_ : Fintype P) (_ : Nonempty P) (f : P → Fin (2 ^ h)),
        Mixes (fun p => (π (f p)).toEquiv) := by
  obtain ⟨P, _, _, s, hs, hlin, hcol⟩ := mixer h
  choose g hg using hlin
  obtain ⟨f⟩ : Nonempty (P ↪ Fin (2 ^ h)) := Function.Embedding.nonempty_of_card_le (by simpa)
  let π i := if hi : ∃ q, f q = i then g hi.choose else LinearEquiv.refl _ _
  have he q : (π (f q)).toEquiv = s q := by
    have hq : ∃ t, f t = f q := ⟨q, rfl⟩
    simpa only [π, dif_pos hq, f.injective hq.choose_spec] using hg q
  exact ⟨π, P, inferInstance, inferInstance, f, by simpa only [he] using hcol⟩

def menu (h : ℕ) := (menu_exists h).choose

theorem menu_samples (h : ℕ) : ∃ (P : Type) (_ : Fintype P) (_ : Nonempty P)
    (f : P → Fin (2 ^ h)), Mixes (fun p => (menu h (f p)).toEquiv) :=
  (menu_exists h).choose_spec

variable {V : Type} {h : ℕ} (E : V → Finset V) (d : V → V → ℕ)
  (l : V → Cell h → ℝ) (p : Fin (2 ^ h))

def marks := Spread E d (fun v => heavy (l v) (menu h p).toEquiv)

def splits (v : V) := ∑ i ∈ range h, (univ.filter (marks E d l p v i)).card

theorem splits_le (v : V) : splits E d l p v < 2 ^ h := by
  have sum (n : ℕ) : (∑ i ∈ range n, (2 : ℕ) ^ i) < 2 ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, pow_succ]; omega
  refine lt_of_le_of_lt (sum_le_sum ?_) (sum h)
  intro i _
  rw [← card_cell]
  exact card_filter_le _ _

def best [Fintype V] : Prop := ∀ q, ∑ v, splits E d l p v ≤ ∑ v, splits E d l q v

theorem best_exists [Fintype V] : ∃ p, best E d l p := by
  obtain ⟨p, _, hp⟩ := univ.exists_min_image (fun p => ∑ v, splits E d l p v) univ_nonempty
  exact ⟨p, fun q => hp _ (mem_univ q)⟩

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# Bad bases in a degree reset

Index contacts by a family and a binary cell within it. Only their two
endpoints are charged on overflow. All positions and contacts use the
same permutation of the blocks.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing

open Finset
open scoped Classical

private theorem incident {X Y : Type} [Fintype X] [Fintype Y]
    (endpt : Y → Bool → X) (bad : Y → Prop) :
    (∑ x, if ∃ y b, bad y ∧ endpt y b = x then (1 : ℝ) else 0) ≤
      2 * ∑ y, if bad y then (1 : ℝ) else 0 := by
  let f (x : X) (p : Y × Bool) := if bad p.1 ∧ endpt p.1 p.2 = x then (1 : ℝ) else 0
  have hf x p : 0 ≤ f x p := by unfold f; split_ifs <;> norm_num
  calc
    _ ≤ ∑ x, ∑ p, f x p := by
      apply sum_le_sum
      intro x _
      split_ifs with hx
      · obtain ⟨y, b, hy, hb⟩ := hx
        have he : f x (y, b) = 1 := if_pos ⟨hy, hb⟩
        rw [← he]
        exact single_le_sum (fun p _ => hf x p) (mem_univ (y, b))
      · exact sum_nonneg fun p _ => hf x p
    _ = _ := by
      rw [sum_comm, Fintype.sum_prod_type, mul_sum]
      apply sum_congr rfl
      intro y _
      by_cases hy : bad y <;> simp [f, hy]

private theorem charge {X Y : Type} [Fintype X] [Fintype Y]
    (endpt : Y → Bool → X) (mass : X → ℝ) (split : X → Prop) (spill : Y → Prop) :
    (∑ x, if split x ∨ ∃ y b, spill y ∧ endpt y b = x then mass x else 0) ≤
      (∑ x, if 2 < mass x then mass x else 0) +
      2 * (∑ x, if split x then (1 : ℝ) else 0) + 4 * ∑ y, if spill y then (1 : ℝ) else 0 := by
  let hit x := ∃ y b, spill y ∧ endpt y b = x
  calc
    _ ≤ ∑ x, ((if 2 < mass x then mass x else 0) +
          2 * (if split x then (1 : ℝ) else 0) + 2 * (if hit x then (1 : ℝ) else 0)) := by
      apply sum_le_sum
      intro x _
      change (if split x ∨ hit x then mass x else 0) ≤ _
      by_cases hs : split x <;> by_cases hh : hit x <;>
        simp only [hs, hh, or_true, or_false, ite_true, ite_false] <;> split_ifs <;> linarith
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
      have := incident endpt spill
      dsimp only [hit]
      linarith

variable {V A : Type} [Fintype V] [Fintype A] {h k : ℕ}
variable (E : V → Finset V) (d : V → V → ℕ) (base : V → ℕ) (q : A → ℕ)
variable (endpt : (Σ c, Cell (q c)) → Bool → Σ v, Cell (base v))
variable (l : V → Cell h → ℝ) (y : A → Cell h → ℝ) (g : ℝ)
variable (π : Equiv.Perm (Cell h))

/-- A split propagated from a cell of load greater than two, or an
endpoint of a contact with load exceeding its mean by more than `1/g`. -/
def BadBase (z : Σ v, Cell (base v)) : Prop :=
  Spread E (fun v u => 8 * d v u) (fun v i z => 2 < load (l v) π i z) z.1 (base z.1) z.2 ∨
  ∃ c b, mean (y c.1) (q c.1) + 1 / g < load (y c.1) π (q c.1) c.2 ∧ endpt c b = z

def badLoad : ℝ :=
  ∑ z, if BadBase E d base q endpt l y g π z then load (l z.1) π (base z.1) z.2 else 0

private theorem charge_splits
    (drop : ∀ v u, u ∈ E v → base u ≤ base v + 8 * d v u)
    (budget : ∀ u, ∑ v, (if u ∈ E v then 1 / (2 : ℝ) ^ (d v u) else 0) ≤ 1 / 2) :
    badLoad E d base q endpt l y g π ≤
      3 * (∑ v, ∑ j ∈ range (h + 1), resetWeight j * excess (l v) π (base v + j)) +
        4 * ∑ c, spills (y c) π (q c) g := by
  let mark v i z := 2 < load (l v) π i z
  have cut v i z (hz : mark v i z) : i < h + 1 := by
    by_contra! bad
    norm_num [mark, load, show ¬ i ≤ h by omega] at hz
  let split (z : Σ v, Cell (base v)) :=
    Spread E (fun v u => 8 * d v u) mark z.1 (base z.1) z.2
  let spill (c : Σ c, Cell (q c)) :=
    mean (y c.1) (q c.1) + 1 / g < load (y c.1) π (q c.1) c.2
  let mass (z : Σ v, Cell (base v)) := load (l z.1) π (base z.1) z.2
  let Q v j := resetWeight j * excess (l v) π (base v + j)
  have hQ v j : 0 ≤ Q v j := by
    unfold Q resetWeight excess
    apply mul_nonneg (by positivity)
    exact sum_nonneg fun z _ => by split_ifs <;> linarith
  have hs : (∑ z, if split z then (1 : ℝ) else 0) ≤ ∑ v, ∑ j ∈ range (h + 1), Q v j := by
    rw [Fintype.sum_sigma]
    apply (base_splits E d mark base h drop budget cut).trans
    apply sum_le_sum
    intro v _
    apply sum_le_sum
    intro j _
    rw [mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (overload_count (l v) π _) (by positivity)
  have hb : (∑ z, if 2 < mass z then mass z else 0) ≤ ∑ v, ∑ j ∈ range (h + 1), Q v j := by
    rw [Fintype.sum_sigma]
    apply sum_le_sum
    intro v _
    have hzero : Q v 0 = excess (l v) π (base v) := by simp [Q, resetWeight]
    exact hzero.symm.trans_le (single_le_sum (fun j _ => hQ v j) (mem_range.mpr (Nat.zero_lt_succ h)))
  have hc : (∑ c, if spill c then (1 : ℝ) else 0) = ∑ c, spills (y c) π (q c) g := by
    rw [Fintype.sum_sigma]
    rfl
  refine le_trans ?_ ((charge endpt mass split spill).trans ?_)
  · unfold badLoad BadBase split spill mass mark
    apply sum_le_sum
    intro z _
    split_ifs <;> rfl
  rw [hc]
  unfold Q at hs hb
  linarith

/-- This quadratic upper bound on the exceptional load can be minimized
using aggregated difference counts. -/
def score (k : ℕ) :=
  3 * (∑ v, ∑ j ∈ range (h + 1), resetWeight j * estimate (l v) π k (base v) j) +
    4 * ∑ c, g ^ 2 * variance (y c) π (q c)

theorem bad_le_score
    (drop : ∀ v u, u ∈ E v → base u ≤ base v + 8 * d v u)
    (budget : ∀ u, ∑ v, (if u ∈ E v then 1 / (2 : ℝ) ^ (d v u) else 0) ≤ 1 / 2)
    (hl : ∀ v x, 0 ≤ l v x ∧ l v x ≤ 1 / (2 : ℝ) ^ k)
    (hb : ∀ v, ∑ x, l v x ≤ (2 : ℝ) ^ (base v)) (hg : 0 < g) :
    badLoad E d base q endpt l y g π ≤ score base q l y g π k := by
  refine (charge_splits E d base q endpt l y g π drop budget).trans ?_
  unfold score
  apply add_le_add
  · refine mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => sum_le_sum fun j _ => ?_) (by norm_num)
    exact mul_le_mul_of_nonneg_left (excess_le_estimate (l v) π (hl v) (hb v) j)
      (by unfold resetWeight; positivity)
  · exact mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => spills_variance _ _ _ hg) (by norm_num)

theorem exists_score
    (hl : ∀ v x, 0 ≤ l v x ∧ l v x ≤ 1 / (2 : ℝ) ^ k)
    (hy : ∀ c x, 0 ≤ y c x ∧ y c x ≤ 1 / (2 : ℝ) ^ k)
    (hb : ∀ v, ∑ x, l v x ≤ (2 : ℝ) ^ (base v))
    (hq : ∀ c, q c ≤ h) :
    ∃ i : Fin (2 ^ h),
      score base q l y g (menu h i).toEquiv k ≤
        144 * resetWeight k / (2 : ℝ) ^ k * (∑ v, ∑ x, l v x) +
        4 * g ^ 2 / (2 : ℝ) ^ k * (∑ c, ∑ x, y c x) := by
  obtain ⟨M, _, _, idx, hp⟩ := menu_samples h
  let p (m : M) := (menu h (idx m)).toEquiv
  let Q m v := ∑ j ∈ range (h + 1), resetWeight j * estimate (l v) (p m) k (base v) j
  let S m c := g ^ 2 * variance (y c) (p m) (q c)
  let L := 48 * resetWeight k / (2 : ℝ) ^ k * (∑ v, ∑ x, l v x)
  let Y := g ^ 2 / (2 : ℝ) ^ k * (∑ c, ∑ x, y c x)
  have hQ : (∑ m, ∑ v, Q m v) ≤ Fintype.card M * L := by
    unfold L
    rw [sum_comm, ← mul_assoc, mul_sum]
    exact sum_le_sum fun v _ => weighted_estimate (l v) hp (hl v) (hb v) (h + 1)
  have hS : (∑ m, ∑ c, S m c) ≤ Fintype.card M * Y := by
    unfold Y
    rw [sum_comm, ← mul_assoc, mul_sum]
    exact sum_le_sum fun c _ => spill_estimate (y c) _ hp (hq c) (hy c) g
  have havg : (∑ m, score base q l y g (p m) k) ≤ ∑ _m : M, (3 * L + 4 * Y) := calc
    _ = ∑ m, (3 * (∑ v, Q m v) + 4 * (∑ c, S m c)) := rfl
    _ ≤ _ := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
      linarith
  obtain ⟨m, _, hm⟩ := exists_le_of_sum_le univ_nonempty havg
  refine ⟨idx m, ?_⟩
  exact hm.trans_eq (by unfold L Y; ring)

/-- A single linear mixer bounds the total load of all bad bases.
The estimate is independent of the number of tether neighbors. -/
theorem bad_bases
    (drop : ∀ v u, u ∈ E v → base u ≤ base v + 8 * d v u)
    (budget : ∀ u, ∑ v, (if u ∈ E v then 1 / (2 : ℝ) ^ (d v u) else 0) ≤ 1 / 2)
    (hl : ∀ v x, 0 ≤ l v x ∧ l v x ≤ 1 / (2 : ℝ) ^ k)
    (hy : ∀ c x, 0 ≤ y c x ∧ y c x ≤ 1 / (2 : ℝ) ^ k)
    (hb : ∀ v, ∑ x, l v x ≤ (2 : ℝ) ^ (base v))
    (hq : ∀ c, q c ≤ h) (hg : 0 < g) :
    ∃ f : Cell h ≃ₗ[ZMod 2] Cell h,
      badLoad E d base q endpt l y g f.toEquiv ≤
        144 * resetWeight k / (2 : ℝ) ^ k * (∑ v, ∑ x, l v x) +
        4 * g ^ 2 / (2 : ℝ) ^ k * (∑ c, ∑ x, y c x) := by
  obtain ⟨f, hf⟩ := exists_score base q l y g hl hy hb hq
  exact ⟨menu h f, (bad_le_score E d base q endpt l y g (menu h f).toEquiv drop budget hl hb hg).trans hf⟩

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# Balanced dyadic partitions

The vertices share a single linear permutation of the block indices.
Loads are normalized by the capacity of one part. In the paper's
notation the minimum length is `A = 2 ^ k` and the edge delay is `2 * d`.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

variable {V : Type} [Fintype V] {h k : ℕ}

/-- The count is bounded across all vertices. Each label has exactly the
indicated prefix as its fiber, with bounded load and length at least `2 ^ k`.
The depth comparison applies in both directions on an undirected edge. -/
theorem balanced_partition (E : V → Finset V) (d : V → V → ℕ)
    (hd : ∀ v u, u ∈ E v → 0 < d v u)
    (hs : ∀ u, ∑ v, (if u ∈ E v then 1 / (2 : ℝ) ^ (d v u) else 0) ≤ 1 / 2)
    (hk : 1 ≤ k) (hkh : k ≤ h) (l : V → Cell h → ℝ)
    (hl : ∀ v x, 0 ≤ l v x ∧ l v x ≤ 1 / (2 : ℝ) ^ k)
    (pick : Fin (2 ^ h)) (opt : best E d l pick) :
    let π := menu h pick
    let parts := fun v => leaves (marks E d l pick v) h
    let label := fun v x => leafAt (marks E d l pick v) (π x)
    (∑ v, ((parts v).card : ℝ)) ≤ Fintype.card V + 16 * (∑ v, ∑ x, l v x) ∧
    (∀ v x, label v x ∈ parts v) ∧
    (∀ v c, c ∈ parts v →
      c.1 ≤ h - k ∧ (∃ hi : c.1 ≤ h, ∀ x, label v x = c ↔ ancestor hi (π x) = c.2) ∧
      2 ^ k ≤ (univ.filter fun x => label v x = c).card ∧
      (∑ x, if label v x = c then l v x else 0) ≤ 1) ∧
    (∀ v u, u ∈ E v → ∀ x, (label u x).1 ≤ (label v x).1 + 2 * d v u) := by
  obtain ⟨P, _, _, sample, hcol⟩ := menu_samples h
  let f (p : P) := (menu h (sample p)).toEquiv
  let M (p : P) (v : V) := heavy (l v) (f p)
  have depth (π : Equiv.Perm (Cell h)) v i z (hz : heavy (l v) π i z) : i < h - k :=
    heavy.depth hkh (fun x => (hl v x).2) hz
  have half (v : V) (x : Cell h) : 0 ≤ l v x ∧ l v x ≤ 1 / 2 := by
    refine ⟨(hl v x).1, (hl v x).2.trans (one_div_le_one_div_of_le (by norm_num) ?_)⟩
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  have hb := spread_bound E d M (fun v => ∑ x, l v x) h
    (fun v => sum_nonneg fun x _ => (hl v x).1) hd hs
    (fun p v i z hz => (depth (f p) v i z hz).trans_le (Nat.sub_le _ _))
    (fun v i => heavy_bound (l v) (half v) f hcol i)
  have havg : (∑ p, ∑ v, ∑ i ∈ range h, ∑ z : Cell i,
      if Spread E d (M p) v i z then (1 : ℝ) else 0) ≤ ∑ _p : P, 16 * (∑ v, ∑ x, l v x) := by
    simpa only [sum_const, card_univ, nsmul_eq_mul, mul_assoc] using hb
  obtain ⟨p, _, hp⟩ := exists_le_of_sum_le univ_nonempty havg
  let π := menu h pick
  let S := marks E d l pick
  have hopt : (∑ v, ∑ i ∈ range h, ∑ z, if S v i z then (1 : ℝ) else 0) ≤
      16 * ∑ v, ∑ x, l v x := by
    have hu := Nat.cast_le (α := ℝ) |>.mpr (opt (sample p))
    simp only [splits, Nat.cast_sum, ← sum_boole] at hu
    exact hu.trans hp
  have stop (v : V) (z : Cell h) : ¬S v h z :=
    fun hz => (Nat.sub_le h k).not_gt (hz.depth (depth π.toEquiv))
  have closed (v : V) (i : ℕ) (_hi : i ≤ h) (c : Cell i) (hm : S v i c) : Reached (S v) i c := by
    intro j hj
    exact hm.up (fun u _ _ hu _ hi => heavy.ancestor (fun x => (hl u x).1) hu hi) j hj.le
  change (∑ v, ((leaves (S v) h).card : ℝ)) ≤ _ ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have count (v : V) : ((leaves (S v) h).card : ℝ) =
        1 + ∑ i ∈ range h, ∑ z : Cell i, if S v i z then (1 : ℝ) else 0 := by
      rw [card_leaves _ (closed v) (stop v), Nat.cast_add, Nat.cast_one, Nat.cast_sum]
      simp only [sum_boole]
    simp only [count, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact add_le_add_right hopt _
  · exact fun v x => leafAt_mem _ _ (stop v _)
  · rintro v ⟨i, c⟩ hc
    obtain ⟨hi, reached, unmarked⟩ := (mem_leaves (S v) _).mp hc
    have small : i ≤ h - k := by
      by_contra! bad
      exact lt_irrefl _ ((reached _ bad).depth (depth π.toEquiv))
    have fiber (x : Cell h) : leafAt (S v) (π x) = ⟨i, c⟩ ↔ ancestor hi (π x) = c :=
      leafAt_eq_iff _ _ hi ⟨reached, unmarked⟩
    refine ⟨small, ⟨hi, ?_⟩, ?_, ?_⟩
    · exact fiber
    · change 2 ^ k ≤ (univ.filter fun x => leafAt (S v) (π.toEquiv x) = ⟨i, c⟩).card
      rw [card_leafAt _ _ hc]
      exact Nat.pow_le_pow_right (by decide) (by omega : k ≤ h - i)
    · apply le_of_not_gt
      intro bad
      change 1 < ∑ x, if leafAt (S v) (π x) = ⟨i, c⟩ then l v x else 0 at bad
      apply unmarked
      apply Spread.start
      exact ⟨hi, by simpa only [fiber, π, LinearEquiv.coe_toEquiv] using bad⟩
  · intro v u hu x
    exact leafDepth_le_add (S u) (S v) (2 * d v u)
      (fun _ _ c hc => Spread.move hu c hc) (π x)

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Mixer.Score -/
section
/-!
# Binary autocorrelations

The unnormalized Walsh transform doubles at each level under iteration.
It diagonalizes convolution on binary addresses. The identities only
use commutative ring operations, including in characteristic two.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Mixer
open Packing Finset

variable {K : Type} [CommRing K] {h : ℕ}

def slice (i : ZMod 2) (f : Cell (h + 1) → K) (x : Cell h) := f (Fin.cons i x)

omit [CommRing K] in
theorem slice_ext {f g : Cell (h + 1) → K} (h₀ : slice 0 f = slice 0 g)
    (h₁ : slice 1 f = slice 1 g) : f = g := by
  funext x
  rw [← Fin.cons_self_tail x]
  have bit : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases bit (x 0) with h | h
  · rw [h]; exact congrFun h₀ _
  · rw [h]; exact congrFun h₁ _

@[simp] theorem slice_add (i) (f g : Cell (h + 1) → K) :
    slice i (f + g) = slice i f + slice i g := rfl

@[simp] theorem slice_sub (i) (f g : Cell (h + 1) → K) :
    slice i (f - g) = slice i f - slice i g := rfl

@[simp] theorem slice_mul (i) (f g : Cell (h + 1) → K) :
    slice i (f * g) = slice i f * slice i g := rfl

omit [CommRing K] in
@[simp] theorem slice_const (i) (z : K) :
    slice (h := h) i (fun _ => z) = fun _ => z := rfl

def walsh : {h : ℕ} → (Cell h → K) → Cell h → K
  | 0, f, x => f x
  | _ + 1, f, x =>
    let a := walsh (slice 0 f) (Fin.tail x)
    let b := walsh (slice 1 f) (Fin.tail x)
    if x 0 = 0 then a + b else a - b

@[simp] theorem slice₀ (f : Cell (h + 1) → K) :
    slice 0 (walsh f) = walsh (slice 0 f) + walsh (slice 1 f) := by
  funext x
  simp [slice, walsh]

@[simp] theorem slice₁ (f : Cell (h + 1) → K) :
    slice 1 (walsh f) = walsh (slice 0 f) - walsh (slice 1 f) := by
  funext x
  simp [slice, walsh]

@[simp] theorem walsh_add (f g : Cell h → K) : walsh (f + g) = walsh f + walsh g := by
  induction h with
  | zero => rfl
  | succ h ih =>
    apply slice_ext <;> simp only [slice₀, slice₁, slice_add, ih] <;>
      funext x <;> simp only [Pi.add_apply, Pi.sub_apply] <;> ring

@[simp] theorem walsh_sub (f g : Cell h → K) : walsh (f - g) = walsh f - walsh g := by
  induction h with
  | zero => rfl
  | succ h ih =>
    apply slice_ext <;> simp only [slice₀, slice₁, slice_sub, ih] <;>
      funext x <;> simp only [Pi.add_apply, Pi.sub_apply] <;> ring

theorem twice (f : Cell h → K) : walsh (walsh f) = (fun _ => (2 : K) ^ h) * f := by
  induction h with
  | zero => funext x; simp [walsh]
  | succ h ih =>
    apply slice_ext <;>
      simp only [slice₀, slice₁, slice_mul, slice_const, walsh_add, walsh_sub, ih] <;>
      funext x <;> simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, pow_succ] <;> ring

def conv (f g : Cell h → K) (z : Cell h) := ∑ x, f x * g (x + z)

private theorem cons_add (i j : ZMod 2) (x y : Cell h) :
    (Fin.cons i x : Cell (h + 1)) + Fin.cons j y = Fin.cons (i + j) (x + y) := by
  funext r
  induction r using Fin.cases <;> simp

theorem split_conv (f g : Cell (h + 1) → K) (i : ZMod 2) :
    slice i (conv f g) = conv (slice 0 f) (slice i g) + conv (slice 1 f) (slice (1 + i) g) := by
  funext z
  let e : ZMod 2 × Cell h ≃ Cell (h + 1) := Fin.consEquiv (fun _ => ZMod 2)
  change (∑ x : Cell (h + 1), f x * g (x + Fin.cons i z)) = _
  rw [← e.sum_comp, Fintype.sum_prod_type]
  change (∑ j : ZMod 2, ∑ x : Cell h, f (Fin.cons j x) * g (Fin.cons j x + Fin.cons i z)) = _
  rw [show (univ : Finset (ZMod 2)) = {0, 1} by decide, sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  simp only [cons_add, zero_add, Pi.add_apply, conv, slice]

theorem walsh_conv (f g : Cell h → K) : walsh (conv f g) = walsh f * walsh g := by
  induction h with
  | zero =>
    funext x
    unfold walsh conv
    rw [Fintype.sum_eq_single x (fun y hy => (hy (Subsingleton.elim _ _)).elim)]
    rw [show x + x = x from Subsingleton.elim _ _]
    rfl
  | succ h ih =>
    apply slice_ext <;> simp only [slice₀, slice₁, slice_mul, split_conv, add_zero,
      show (1 : ZMod 2) + 1 = 0 by decide, walsh_add, ih] <;>
      funext x <;> simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] <;> ring

/-- Two butterfly transforms and entrywise squaring compute the
autocorrelation times the number of blocks. -/
theorem autocorrelation (f : Cell h → K) :
    walsh (walsh f * walsh f) = (fun _ => (2 : K) ^ h) * conv f f := by
  rw [← walsh_conv, twice]

end OAI.LinearAlgebra.MatrixExponent.Mixer
end

/-!
# Aggregating the reset score by depth and binary difference

Only the uncentered second moments depend on the mixer. Consequently
one array, indexed by depth and by block difference, suffices to
compare all linear mixers. The arrays of the individual positions
and contacts are formed from their autocorrelations.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Mixer
open Packing Finset
open scoped Classical

abbrev Perm (h : ℕ) := Cell h ≃ₗ[ZMod 2] Cell h
abbrev Coeff (h : ℕ) := Fin (h + 1) → Cell h → ℝ

variable {h : ℕ} (p : Perm h)

def eval : Coeff h →ₗ[ℝ] ℝ where
  toFun f := ∑ i : Fin (h + 1), ∑ z, if ancestor i.is_le (p z) = 0 then f i z else 0
  map_add' f g := by
    simp only [Pi.add_apply, ← sum_add_distrib, ite_add_ite, add_zero]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_sum, mul_ite, mul_zero, RingHom.id_apply]

def atDepth (l : Cell h → ℝ) (i : ℕ) : Coeff h :=
  fun j z => if j.val = i then conv l l z else 0

private theorem moment (l : Cell h → ℝ) {i : ℕ} (hi : i ≤ h) :
    (∑ z, (load l p.toEquiv i z) ^ 2) =
      ∑ z, if ancestor hi (p z) = 0 then conv l l z else 0 := by
  rw [square_load _ _ _ hi]
  have he (z : Cell h) : (if ancestor hi (p z) = 0 then conv l l z else 0) =
      ∑ x, if ancestor hi (p z) = 0 then l x * l (x + z) else 0 := by
    split_ifs <;> simp [conv]
  simp_rw [he]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← Equiv.sum_comp (Equiv.addLeft x)]
  apply sum_congr rfl
  intro z _
  change (if ancestor hi (p x) = ancestor hi (p (x + z)) then l x * l (x + z) else 0) = _
  rw [map_add, show ancestor hi (p x + p z) = ancestor hi (p x) + ancestor hi (p z) from rfl]
  simp

theorem eval_atDepth (l : Cell h → ℝ) (i : ℕ) :
    eval p (atDepth l i) = ∑ z, (load l p.toEquiv i z) ^ 2 := by
  change (∑ j : Fin (h + 1), ∑ z, if ancestor j.is_le (p z) = 0 then atDepth l i j z else 0) = _
  by_cases hi : i ≤ h
  · rw [Fintype.sum_eq_single (⟨i, by omega⟩ : Fin (h + 1))]
    · simpa only [atDepth, ite_true] using (moment p l hi).symm
    · intro j hj
      have : j.val ≠ i := fun he => hj (Fin.ext he)
      simp [atDepth, this]
  · have hn (j : Fin (h + 1)) : j.val ≠ i := by have := j.isLt; omega
    simp [atDepth, hn, load, hi]

private theorem estimate_diff (q : Perm h) (l : Cell h → ℝ) (k b j : ℕ) :
    estimate l p.toEquiv k b j - estimate l q.toEquiv k b j =
      2 * (eval p - eval q) (atDepth l (b + j)) := by
  rw [LinearMap.sub_apply, eval_atDepth, eval_atDepth]
  unfold estimate
  split_ifs with hi hk
  · rw [variance_eq _ _ _ hi, variance_eq _ _ _ hi]
    ring
  · rw [sum_cross _ _ _ hi, sum_cross _ _ _ hi]
    ring
  · simp [load, hi]

variable {V A : Type} [Fintype V] [Fintype A]
  (base : V → ℕ) (depth : A → ℕ) (l : V → Cell h → ℝ) (y : A → Cell h → ℝ) (g : ℝ)

def coefficients : Coeff h :=
  3 • (∑ v, ∑ j ∈ range (h + 1), (2 * resetWeight j) • atDepth (l v) (base v + j)) +
    4 • ∑ c, g ^ 2 • atDepth (y c) (depth c)

/-- The sign of the cost difference is exactly the sign of the difference
of the two tests on the aggregated array. -/
theorem score_diff (q : Perm h) (hd : ∀ c, depth c ≤ h) (k : ℕ) :
    score base depth l y g p.toEquiv k - score base depth l y g q.toEquiv k =
      (eval p - eval q) (coefficients base depth l y g) := by
  let f := eval p - eval q
  have h₁ (v : V) : f (∑ j ∈ range (h + 1), (2 * resetWeight j) • atDepth (l v) (base v + j)) =
      (∑ j ∈ range (h + 1), resetWeight j * estimate (l v) p.toEquiv k (base v) j) -
      (∑ j ∈ range (h + 1), resetWeight j * estimate (l v) q.toEquiv k (base v) j) := by
    rw [map_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, ← mul_sub, estimate_diff]
    unfold f
    ring
  have h₂ c : f (g ^ 2 • atDepth (y c) (depth c)) =
      g ^ 2 * variance (y c) p.toEquiv (depth c) - g ^ 2 * variance (y c) q.toEquiv (depth c) := by
    unfold f
    rw [map_smul, smul_eq_mul, LinearMap.sub_apply, eval_atDepth, eval_atDepth,
      variance_eq _ _ _ (hd c), variance_eq _ _ _ (hd c)]
    ring
  change _ = f _
  rw [coefficients, map_add, map_nsmul, map_nsmul, map_sum, map_sum]
  simp only [h₁, h₂, sum_sub_distrib, score, nsmul_eq_mul, Nat.cast_ofNat]
  ring

end OAI.LinearAlgebra.MatrixExponent.Mixer
end

/-!
# Butterfly circuits with a fixed dictionary

All arithmetic uses encoded words. One table computes the two butterfly
outputs together. A second table squares a word. The tensor entries of
both tables are zero or one in the network's ground field.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Mixer

open Packing
open scoped Classical

variable {a : Wire}

def read : (h : ℕ) → Val (tree h a) → Cell h → Val a
  | 0, x, _ => x
  | h + 1, x, j => if j 0 = 0 then read h x.1 (Fin.tail j) else read h x.2 (Fin.tail j)

private def rows (s : Val a → Val a) : (h : ℕ) → Val (tree h a) → Val (tree h a)
  | 0, x => s x
  | h + 1, x => (rows s h x.1, rows s h x.2)

private def both (g : Val (.pair a a) → Val (.pair a a)) :
    (h : ℕ) → Val (tree (h + 1) a) → Val (tree (h + 1) a)
  | 0, x => g x
  | h + 1, x =>
    let u := both g h (x.1.1, x.2.1)
    let v := both g h (x.1.2, x.2.2)
    ((u.1, v.1), (u.2, v.2))

private theorem read_rows (s : Val a → Val a) (h : ℕ) (x : Val (tree h a)) (j : Cell h) :
    read h (rows s h x) j = s (read h x j) := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [read, rows]; split_ifs <;> exact ih _ _

private theorem read_both (g : Val (.pair a a) → Val (.pair a a)) (h : ℕ)
    (x : Val (tree (h + 1) a)) (j : Cell h) :
    (read h (both g h x).1 j, read h (both g h x).2 j) = g (read h x.1 j, read h x.2 j) := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [read, both]; split_ifs <;> exact ih _ _

variable {K F : Type} [CommRing K] [Field F] (e : Val a ≃ K)

def step (p : Val (.pair a a)) : Val (.pair a a) :=
  (e.symm (e p.1 + e p.2), e.symm (e p.1 - e p.2))

def square (x : Val a) : Val a := e.symm (e x * e x)

def butterfly : (h : ℕ) → Val (tree h a) → Val (tree h a)
  | 0, x => x
  | h + 1, x => both (step e) h (butterfly h x.1, butterfly h x.2)

def correlation (h : ℕ) (x : Val (tree h a)) :=
  butterfly e h (rows (square e) h (butterfly e h x))

def view (h : ℕ) (x : Val (tree h a)) (j : Cell h) := e (read h x j)

theorem view_butterfly (h : ℕ) (x : Val (tree h a)) :
    view e h (butterfly e h x) = walsh (view e h x) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have h₀ : slice 0 (view e (h + 1) x) = view e h x.1 := by funext j; simp [view, read, slice]
    have h₁ : slice 1 (view e (h + 1) x) = view e h x.2 := by funext j; simp [view, read, slice]
    funext j
    rw [walsh, h₀, h₁, ← ih, ← ih]
    have hp := read_both (step e) h (butterfly e h x.1, butterfly e h x.2) (Fin.tail j)
    obtain ⟨hl, hr⟩ := Prod.mk.inj hp
    simp only [view, read, butterfly]
    split_ifs <;> simp only [hl, hr, Equiv.apply_symm_apply]

theorem view_correlation (h : ℕ) (x : Val (tree h a)) :
    view e h (correlation e h x) = (fun _ => (2 : K) ^ h) * conv (view e h x) (view e h x) := by
  have sq y : view e h (rows (square e) h y) = view e h y * view e h y := by
    funext j
    simp [view, read_rows, square]
  rw [correlation, view_butterfly, sq, view_butterfly, autocorrelation]

variable {u m : ℕ} {L : Set (Table F)}

private theorem net_rows {s : Val a → Val a} (hs : DWide F u L a a s m) (h : ℕ) :
    DWide F u L (tree h a) (tree h a) (rows s h) (2 ^ h * m) := by
  induction h with
  | zero => simpa [rows] using hs
  | succ h ih => rw [pow_succ', mul_assoc, two_mul]; exact ih.par ih

private theorem net_both {s : Val (.pair a a) → Val (.pair a a)}
    (hs : DWide F u L (.pair a a) (.pair a a) s m) (h : ℕ) :
    DWide F u L (tree (h + 1) a) (tree (h + 1) a) (both s h) (2 ^ h * m) := by
  induction h with
  | zero => simpa [both] using hs
  | succ h ih =>
    rw [pow_succ', mul_assoc, two_mul]
    exact ((ih.par ih).pre (.middle _ _ _ _)).post (.middle _ _ _ _)

private theorem net_butterfly (hu : 3 ≤ u) (hm : 4 * wd a ≤ m)
    (hs : DWide F u L (.pair a a) (.pair a a) (step e) m) (h : ℕ) :
    DWide F u L (tree h a) (tree h a) (butterfly e h) (2 ^ h * (h + 1) * m) := by
  induction h with
  | zero =>
    exact (DWide.of_dnet hu (DNet.id F a)).mono (by simpa using hm)
  | succ h ih =>
    refine ((ih.par ih).comp (net_both hs h)).mono ?_
    rw [pow_succ]
    nlinarith only [Nat.zero_le (2 ^ h * m)]

private def operation (F : Type) [Field F] (b : Wire) (s : Val b → Val b) : Table F :=
  ⟨b, b, fun x y => if s x = y then 1 else 0⟩

def dictionary (F : Type) [Field F] : Finset (Table F) :=
  {operation F (.pair a a) (step e), operation F a (square e)}

theorem dictionary_size : (dictionary e F).card ≤ 2 := Finset.card_le_two

theorem dictionary_arity {t : Table F} (ht : t ∈ dictionary e F) :
    wd t.1 + wd t.2.1 ≤ 4 * wd a := by
  simp only [dictionary, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;> simp only [operation, wd] <;> omega

/-- Quasilinear station and port count, independent of the arithmetic
of the encoded ring. -/
theorem correlation_net (h : ℕ) (hu : 3 ≤ u) (hw : 4 * wd a ≤ u) :
    DWide F u (dictionary e F) (tree h a) (tree h a) (correlation e h)
      (2 ^ h * (2 * h + 3) * (1 + 4 * wd a)) := by
  let m := 1 + 4 * wd a
  have table (b : Wire) (s : Val b → Val b) (hb : wd b + wd b ≤ 4 * wd a)
      (ht : operation F b s ∈ dictionary e F) : DWide F u (dictionary e F) b b s m :=
    ⟨_, Nat.add_le_add_left hb _, .table _ _ _ (hb.trans hw) (.inr ht)⟩
  have t := net_butterfly e hu (by unfold m; omega)
    (table (.pair a a) (step e) (by simp only [wd]; omega) (by simp [dictionary])) h
  have b := net_rows (table a (square e) (by omega) (by simp [dictionary])) h
  exact ((t.comp b).comp t).mono (by unfold m; exact le_of_eq (by ring))

end OAI.LinearAlgebra.MatrixExponent.Mixer
end

/-!
# Exact integer autocorrelations in bounded binary words

For `2^h` inputs bounded by `2^d` choose `2(h+d)+1` bits per
word. Compute modulo that word size throughout the two transforms.
The final scaled integer is below the modulus. It can therefore be
recovered even though some intermediate operations may wrap.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Mixer

open Packing Finset

def wordCode (n : ℕ) : Val (word n) ≃ ZMod (2 ^ n) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_congr (bits (word n)), Fintype.card_fun, card_slots, wd_word,
      Fintype.card_bool, ZMod.card])

def write {a : Wire} : (h : ℕ) → (Cell h → Val a) → Val (tree h a)
  | 0, f => f 0
  | h + 1, f => (write h (slice 0 f), write h (slice 1 f))

theorem read_write {a : Wire} (h : ℕ) (f : Cell h → Val a) : read h (write h f) = f := by
  induction h with
  | zero => funext x; exact congrArg f (Subsingleton.elim _ _)
  | succ h ih =>
    apply slice_ext <;> funext x <;> simp [slice, read, write, ih]

def encode (h n : ℕ) (u : Cell h → ℕ) :=
  write h (fun x => (wordCode n).symm (u x : ZMod (2 ^ n)))

theorem exact_correlation (h d : ℕ) (u : Cell h → ℕ) (hu : ∀ x, u x ≤ 2 ^ d) (z : Cell h) :
    let n := 2 * (h + d) + 1
    let e := wordCode n
    (view e h (correlation e h (encode h n u)) z).val = 2 ^ h * ∑ x, u x * u (x + z) := by
  intro n e
  have he : view e h (encode h n u) = fun x => (u x : ZMod (2 ^ n)) := by
    funext x
    simp only [encode, view, read_write, e, Equiv.apply_symm_apply]
  have hlim : 2 ^ h * (∑ x, u x * u (x + z)) < 2 ^ n := calc
    _ ≤ 2 ^ h * ∑ _x : Cell h, 2 ^ d * 2 ^ d :=
      Nat.mul_le_mul_left _ (sum_le_sum fun x _ => Nat.mul_le_mul (hu x) (hu (x + z)))
    _ = 2 ^ (2 * (h + d)) := by
      rw [sum_const, card_univ, card_cell, Nat.nsmul_eq_mul, two_mul]
      simp only [pow_add]
      ring
    _ < _ := Nat.pow_lt_pow_right (by decide) (by unfold n; omega)
  rw [view_correlation, he]
  change ((2 : ZMod (2 ^ n)) ^ h * ∑ x, (u x : ZMod (2 ^ n)) * u (x + z)).val = _
  simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] using ZMod.val_natCast_of_lt hlim

end OAI.LinearAlgebra.MatrixExponent.Mixer
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Packing.ResetLocation -/
/-!
# Selecting bases and a common mixer

The total exceptional load can be made arbitrarily small. The length
parameter `k` is fixed before the group size, graph and loads. The
delay bound `s` is only imposed on core contacts.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing

open Finset
open scoped Classical

/-- Quantitative bad-base estimate with loads normalized by `FB`.
The maximum base length is `2^(h-a)` and the minimum is `F = 2^k`. -/
theorem reset_bases (j s : ℕ) (D ε : ℝ) (hD : 0 < D) (hε : 0 < ε) :
    ∃ k ≥ j, ∀ (V A : Type) [Fintype V] [Fintype A] (h a : ℕ), a + k ≤ h →
    ∀ (E : V → Finset V) (d : V → V → ℕ) (ends : A → Bool → V)
      (l : V → Cell h → ℝ) (y : A → Cell h → ℝ),
    (∀ u, ∑ v, (if u ∈ E v then 1 / (2 : ℝ) ^ (d v u) else 0) ≤ 1 / 2) →
    (∀ c t, ends c (!t) ∈ E (ends c t) ∧ 8 * d (ends c t) (ends c (!t)) ≤ s) →
    (∀ v, (∑ c, ∑ t : Bool, if ends c t = v then (1 : ℝ) else 0) ≤ D) →
    (∀ v x, 0 ≤ l v x ∧ l v x ≤ 1 / (2 : ℝ) ^ k) →
    (∀ c x, 0 ≤ y c x ∧ y c x ≤ 1 / (2 : ℝ) ^ k) →
    (∀ v, (∑ c, ∑ t : Bool, if ends c t = v then ∑ x, y c x else 0) ≤ ∑ x, l v x) →
    let g := D * (2 : ℝ) ^ s
    ∃ (base : V → ℕ) (f : Cell h ≃ₗ[ZMod 2] Cell h),
      (∀ v, a ≤ base v ∧ base v ≤ h - k ∧ (∑ x, l v x) ≤ (2 : ℝ) ^ (base v)) ∧
      (∀ v u, u ∈ E v → base u ≤ base v + 8 * d v u) ∧
      (∑ v, (2 : ℝ) ^ (base v)) ≤ 2 * Fintype.card V * (2 : ℝ) ^ a + 4 * (∑ v, ∑ x, l v x) ∧
      (∀ v (z : Cell (base v)),
        (∑ c, ∑ t, ∑ w, if contactEnd base ends ⟨c, w⟩ t = ⟨v, z⟩ then (1 : ℝ) else 0) ≤ g ∧
        (∑ c, ∑ t, ∑ w, if contactEnd base ends ⟨c, w⟩ t = ⟨v, z⟩
          then mean (y c) (contactDepth base ends c) + 1 / g else 0) ≤ 2) ∧
      badLoad E d base (contactDepth base ends) (contactEnd base ends) l y g f.toEquiv ≤
        ε * (∑ v, ∑ x, l v x) := by
  obtain ⟨k, hk, small⟩ := small_resetWeight (D * (2 : ℝ) ^ s) ε hε j
  refine ⟨k, hk, ?_⟩
  intro V A _ _ h a ha E d ends l y budget hadj degree hl hy incident g
  have hg : 0 < g := by unfold g; positivity
  have mass v : 0 ≤ ∑ x, l v x := sum_nonneg fun x _ => (hl v x).1
  have lim v : (∑ x, l v x) ≤ (2 : ℝ) ^ (h - k) := calc
    _ ≤ ∑ _x : Cell h, 1 / (2 : ℝ) ^ k := sum_le_sum (fun x _ => (hl v x).2)
    _ = _ := by
      simp only [sum_const, card_univ, card_cell, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
        mul_one_div, div_eq_iff (by positivity : (2 : ℝ) ^ k ≠ 0), ← pow_add,
        Nat.sub_add_cancel (by omega : k ≤ h)]
  obtain ⟨base, hb, drop, count⟩ := choose_bases E d budget a (h - k) (by omega)
    (fun v => ∑ x, l v x) (fun v => ⟨mass v, lim v⟩)
  have hq c : contactDepth base ends c ≤ h := by
    exact max_le ((hb _).2.1.trans (Nat.sub_le _ _)) ((hb _).2.1.trans (Nat.sub_le _ _))
  obtain ⟨f, hf⟩ := bad_bases E d base (contactDepth base ends) (contactEnd base ends) l y g
    drop budget hl hy (fun v => (hb v).2.2) hq hg
  refine ⟨base, f, hb, drop, count, ?_, hf.trans ?_⟩
  · intro v z
    have gap c t (ht : ends c t = v) : contactDepth base ends c ≤ base v + s := by
      subst v
      obtain ⟨he, hs⟩ := hadj c t
      have hdrop := (drop _ _ he).trans (Nat.add_le_add_left hs _)
      cases t <;> simp_all only [Bool.not_false, Bool.not_true, contactDepth] <;> omega
    exact ⟨reservation_count base ends v z s D gap (degree v),
      reservation_bound base ends (fun c => ∑ x, y c x) v z s D hD gap (degree v)
        ((incident v).trans (hb v).2.2)⟩
  · have total : (∑ c, ∑ x, y c x) ≤ ∑ v, ∑ x, l v x := by
      apply le_trans _ (sum_le_sum (s := univ) fun v _ => incident v)
      rw [sum_comm (s := (univ : Finset V))]
      apply sum_le_sum
      intro c _
      rw [sum_comm (s := (univ : Finset V))]
      simp only [sum_ite_eq, mem_univ, ite_true]
      exact single_le_sum (fun _ _ => sum_nonneg fun x _ => (hy c x).1) (mem_univ false)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right small (sum_nonneg fun v _ => mass v))
    rw [add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left total (by positivity)) _

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# Subdivision of reset bases

Force all cells above each base to split. Below it, split only if the
load is above twice the normalized capacity or a neighbor forces the split.
Good bases survive unchanged.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing

open Finset
open scoped Classical

variable {V : Type} {h k : ℕ}
variable (E : V → Finset V) (d : V → V → ℕ) (base : V → ℕ)
variable (l : V → Cell h → ℝ) (π : Equiv.Perm (Cell h))

def ResetSplit (v : V) (i : ℕ) (z : Cell i) : Prop :=
  i < base v ∨ Spread E (fun v u => 8 * d v u) (fun v i z => 2 < load (l v) π i z) v i z

theorem reset_leaves (hk : k ≤ h) (hb : ∀ v, base v ≤ h - k)
    (drop : ∀ v u, u ∈ E v → base u ≤ base v + 8 * d v u)
    (hl : ∀ v x, l v x ≤ 1 / (2 : ℝ) ^ k) :
    let M := ResetSplit E d base l π
    (∀ v x, leafAt (M v) (π x) ∈ leaves (M v) h) ∧
    (∀ v c, c ∈ leaves (M v) h →
      base v ≤ c.1 ∧ c.1 ≤ h - k ∧ (∃ hi : c.1 ≤ h,
        ∀ x, leafAt (M v) (π x) = c ↔ ancestor hi (π x) = c.2) ∧
        2 ^ k ≤ (univ.filter fun x => leafAt (M v) (π x) = c).card ∧
        (∑ x, if leafAt (M v) (π x) = c then l v x else 0) ≤ 2) ∧
    (∀ v u, u ∈ E v → ∀ x : Cell h, leafDepth (M u) x ≤ leafDepth (M v) x + 16 * d v u) := by
  intro M
  have high v i z (hm : 2 < load (l v) π i z) : i < h - k := by
    unfold load at hm
    split_ifs at hm with hi
    · exact heavy.depth hk (hl v) ⟨hi, lt_trans (by norm_num) hm⟩
    · norm_num at hm
  have small v i z (hm : M v i z) : i < h - k := by
    rcases hm with hh | hh
    · exact hh.trans_le (hb v)
    · exact hh.depth high
  have stop v x : ¬M v h x := fun hc => (Nat.sub_le h k).not_gt (small _ _ _ hc)
  refine ⟨fun v x => leafAt_mem _ _ (stop v _), ?_, ?_⟩
  · rintro v ⟨i, z⟩ hc
    obtain ⟨hi, reached, unmarked⟩ := (mem_leaves (M v) _).mp hc
    have hj : i ≤ h - k := by
      by_contra! bad
      exact lt_irrefl _ (small _ _ _ (reached _ bad))
    have fiber (x : Cell h) : leafAt (M v) (π x) = ⟨i, z⟩ ↔ ancestor hi (π x) = z :=
      leafAt_eq_iff _ _ hi ⟨reached, unmarked⟩
    refine ⟨le_of_not_gt fun hh => unmarked (.inl hh), hj, ⟨hi, fiber⟩, ?_, ?_⟩
    · rw [card_leafAt _ _ hc]
      exact Nat.pow_le_pow_right (by decide) (by omega : k ≤ h - i)
    · have hload : load (l v) π i z ≤ 2 :=
        le_of_not_gt fun hh => unmarked (.inr (.start hh))
      simpa only [load, dif_pos hi, fiber] using hload
  · intro v u hu x
    rw [show 16 * d v u = 2 * (8 * d v u) by omega]
    apply leafDepth_le_add
    intro i _ c hc
    rcases hc with hh | hh
    · left
      have := drop v u hu
      omega
    · exact .inr (.move (d := fun v u => 8 * d v u) (M := fun v i z => 2 < load (l v) π i z) hu c hh)

theorem good_leaf {A : Type} (q : A → ℕ) (endpt : (Σ c, Cell (q c)) → Bool → Σ v, Cell (base v))
    (y : A → Cell h → ℝ) (g : ℝ) (v : V) (z : Cell (base v))
    (good : ¬BadBase E d base q endpt l y g π ⟨v, z⟩) :
    Leaf (ResetSplit E d base l π v) (base v) z := by
  refine ⟨fun _ hi => .inl hi, ?_⟩
  rintro (hh | hh)
  · exact lt_irrefl _ hh
  · exact good (.inl hh)

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# Packing one dyadic group

Use the two host degree bounds separately. Only the core degree enters
the bound on the number of destinations of one source part.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

variable {V : Type} [Fintype V] {h k : ℕ}

/-- At depth `i`, at most `2 ^ s` destination parts meet a given
source part if they all have depth at most `i + s`. -/
theorem neighbors_le (π : Cell h → Cell h) (a b : Cell h → Σ i, Cell i)
    (c : Σ i, Cell i) (hc : c.1 ≤ h)
    (ha : ∀ x, a x = c → ancestor hc (π x) = c.2)
    (hb : ∀ x, ∃ hj : (b x).1 ≤ h, ∀ y, b y = b x ↔ ancestor hj (π y) = (b x).2)
    (s : ℕ) (hd : ∀ x, a x = c → (b x).1 ≤ c.1 + s) :
    ((univ.filter fun x => a x = c).image b).card ≤ 2 ^ s := by
  let T := (univ.filter fun x => a x = c).image b
  have rep (z : T) : ∃ x, a x = c ∧ b x = z.val := by
    simpa only [T, mem_image, mem_filter, mem_univ, true_and] using z.property
  choose p hp hq using rep
  let code (z : T) : Cell s := fun j =>
    if hj : c.1 + j.val < h then π (p z) ⟨c.1 + j.val, hj⟩ else 0
  have inj : Function.Injective code := by
    intro z w he
    obtain ⟨hj, hf⟩ := hb (p w)
    have hle := hd _ (hp w)
    apply Subtype.ext
    rw [← hq z, ← hq w, hf, ← (hf _).mp rfl]
    funext j
    by_cases hi : j.val < c.1
    · exact congrFun ((ha _ (hp z)).trans (ha _ (hp w)).symm) ⟨j.val, hi⟩
    · have hh : c.1 + (j.val - c.1) = j.val := by omega
      have e := congrFun he ⟨j.val - c.1, by omega⟩
      simpa [code, hh, j.isLt.trans_le hj, ancestor, Fin.castLE] using e
  simpa only [Fintype.card_coe, card_cell] using Fintype.card_le_of_injective code inj

private theorem weight_quarter (s : Finset V) (D m : ℕ) (hD : 0 < D)
    (hs : s.card ≤ D) (hm : 2 ≤ m) :
    (∑ v, if v ∈ s then 1 / (2 : ℝ) ^ (m * Nat.clog 2 (2 * D)) else 0) ≤ 1 / 4 := by
  let n := Nat.clog 2 (2 * D)
  have hn : 1 ≤ n := Nat.clog_pos (by decide) (by omega)
  have hp : 4 * D ≤ 2 ^ (m * n) := calc
    4 * D = (2 * D) * 2 := by omega
    _ ≤ (2 ^ n) * 2 := Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
    _ ≤ 2 ^ (m * n) := Nat.pow_le_pow_right (by decide : 0 < 2)
      ((show n + 1 ≤ 2 * n by omega).trans (Nat.mul_le_mul_right _ hm))
  have hc : (s.card : ℝ) * 4 ≤ (2 : ℝ) ^ (m * n) := by
    exact_mod_cast (show s.card * 4 ≤ 2 ^ (m * n) by omega)
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one_div,
    div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
  exact hc

/-- Each of the core and tether classes consumes at most a quarter of
the incoming weight budget. -/
theorem edge_weight_sum (E C : V → Finset V) (Δ D m : ℕ) (hΔ : 0 < Δ) (hD : 0 < D)
    (eSym : ∀ v u, u ∈ E v → v ∈ E u) (cSym : ∀ v u, u ∈ C v → v ∈ C u)
    (eDeg : ∀ v, (E v).card ≤ D) (cDeg : ∀ v, (C v).card ≤ Δ) (hm : 2 ≤ m) (u : V) :
    (∑ v, if u ∈ E v then
      1 / (2 : ℝ) ^ (m * Nat.clog 2 (2 * if u ∈ C v then Δ else D)) else 0) ≤ 1 / 2 := by
  let w (n : ℕ) := 1 / (2 : ℝ) ^ (m * Nat.clog 2 (2 * n))
  have hw (n : ℕ) : 0 ≤ w n := by unfold w; positivity
  calc
    _ ≤ ∑ v, ((if v ∈ C u then w Δ else 0) + (if v ∈ E u then w D else 0)) := by
      apply sum_le_sum
      intro v _
      by_cases he : u ∈ E v
      · by_cases hc : u ∈ C v
        · simp [he, hc, cSym _ _ hc, eSym _ _ he, w]
        · have hnc : v ∉ C u := fun hx => hc (cSym _ _ hx)
          simp [he, hc, hnc, eSym _ _ he, w]
      · rw [if_neg he]
        exact add_nonneg (ite_nonneg (hw _) le_rfl) (ite_nonneg (hw _) le_rfl)
    _ ≤ 1 / 4 + 1 / 4 := by
      rw [sum_add_distrib]
      exact add_le_add (weight_quarter _ _ _ hΔ (cDeg u) hm)
        (weight_quarter _ _ _ hD (eDeg u) hm)
    _ = _ := by norm_num

def delay (C : V → Finset V) (Δ D : ℕ) (v u : V) :=
  32 * Nat.clog 2 (2 * if u ∈ C v then Δ else D)

def relative (k : ℕ) (B : ℝ) (l : V → Cell h → ℝ) (v : V) (x : Cell h) :=
  l v x / ((2 : ℝ) ^ k * B)

/-- Use any minimizer of the total propagated split count. -/
def groupBy (E C : V → Finset V) (Δ D : ℕ) (hΔ : 0 < Δ) (hD : 0 < D)
    (eSym : ∀ v u, u ∈ E v → v ∈ E u) (cSym : ∀ v u, u ∈ C v → v ∈ C u)
    (sub : ∀ v, C v ⊆ E v) (eDeg : ∀ v, (E v).card ≤ D) (cDeg : ∀ v, (C v).card ≤ Δ)
    (hk : 1 ≤ k) (hkh : k ≤ h) (B : ℝ) (hB : 0 < B)
    (l : V → Cell h → ℝ) (hl : ∀ v x, 0 ≤ l v x ∧ l v x ≤ B)
    (pick : Fin (2 ^ h)) (opt : best E (delay C Δ D) (relative k B l) pick) :
    Grouping E C Δ D k B l := by
  let d (v u : V) := 32 * Nat.clog 2 (2 * if u ∈ C v then Δ else D)
  have hd (v u : V) (_ : u ∈ E v) : 0 < d v u := by
    apply Nat.mul_pos (by decide : 0 < 32)
    apply Nat.clog_pos (by decide)
    split_ifs <;> omega
  let b := (2 : ℝ) ^ k * B
  have hb : 0 < b := mul_pos (by positivity) hB
  have hn v x : 0 ≤ l v x / b ∧ l v x / b ≤ 1 / (2 : ℝ) ^ k := by
    refine ⟨div_nonneg (hl v x).1 hb.le, (div_le_iff₀ hb).mpr ?_⟩
    simpa [b, ← mul_assoc] using (hl v x).2
  let π := menu h pick
  let M := marks E d (fun v x => l v x / b) pick
  let parts v := leaves (M v) h
  let label v x := leafAt (M v) (π x)
  have ok := balanced_partition E d hd
    (edge_weight_sum E C Δ D 32 hΔ hD eSym cSym eDeg cDeg (by decide)) hk hkh _ hn pick opt
  have total := ok.1
  have mem := ok.2.1
  have part := ok.2.2.1
  have edge := ok.2.2.2
  have hedge v u (hu : u ∈ E v) x : (label u x).1 ≤ (label v x).1 +
      64 * Nat.clog 2 (2 * if u ∈ C v then Δ else D) := by
    simpa only [d, ← mul_assoc, Nat.reduceMul] using edge v u hu x
  refine ⟨π, parts, label, ?_, mem, ?_, hedge, ?_⟩
  · change (∑ v, ((parts v).card : ℝ)) ≤ _ at total
    simpa only [div_eq_mul_inv, ← sum_mul, mul_assoc, b] using total
  · intro v c hc
    obtain ⟨hdepth, pref, hsize, hload⟩ := part v c hc
    refine ⟨hdepth, pref, hsize, (div_le_one hb).mp ?_⟩
    change (∑ x, if label v x = c then l v x / b else 0) ≤ 1 at hload
    simpa only [div_eq_mul_inv, sum_mul, ite_mul, zero_mul] using hload
  · intro v c hc
    obtain ⟨hi, hp⟩ := (part v c hc).2.1
    calc
      _ ≤ ∑ _u ∈ C v, 2 ^ (64 * Nat.clog 2 (2 * Δ)) := by
        refine sum_le_sum fun u hu => neighbors_le π _ _ c hi (fun x => (hp x).mp)
          (fun x => (part u _ (mem u x)).2.1) _ ?_
        intro x hx
        change label v x = c at hx
        simpa only [if_pos hu, hx] using hedge v u (sub v hu) x
      _ ≤ _ := by
        rw [sum_const, Nat.nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ (cDeg v)

theorem pack_group (E C : V → Finset V) (Δ D : ℕ) (hΔ : 0 < Δ) (hD : 0 < D)
    (eSym : ∀ v u, u ∈ E v → v ∈ E u) (cSym : ∀ v u, u ∈ C v → v ∈ C u)
    (sub : ∀ v, C v ⊆ E v) (eDeg : ∀ v, (E v).card ≤ D) (cDeg : ∀ v, (C v).card ≤ Δ)
    (hk : 1 ≤ k) (hkh : k ≤ h) (B : ℝ) (hB : 0 < B)
    (l : V → Cell h → ℝ) (hl : ∀ v x, 0 ≤ l v x ∧ l v x ≤ B) :
    Nonempty (Grouping E C Δ D k B l) := by
  obtain ⟨p, hp⟩ := best_exists E (delay C Δ D) (relative k B l)
  exact ⟨groupBy E C Δ D hΔ hD eSym cSym sub eDeg cDeg hk hkh B hB l hl p hp⟩

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# Distributing indivisible core wire units

A unit belongs to one block and one oriented contact. Both counts of the
same units are needed: load at a contact for reserving links and load
at the endpoint occurrences for packing whole tensors.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing

open Finset
open scoped Classical

variable {V A U : Type} {h : ℕ}

structure Demands (V A U : Type) (h : ℕ) where
  ends : A → Bool → V
  contact : U → A
  ix : U → Cell h

namespace Demands

variable (T : Demands V A U h)

def point (i : U) (t : Bool) := (T.ends (T.contact i) t, T.ix i)

def edge (i : U) := (T.contact i, T.ix i)

variable [Fintype U]

def amounts (u : ℝ) (c : A) (x : Cell h) := push T.edge (fun _ => u) (c, x)

def incident (u : ℝ) (v : V) (x : Cell h) :=
  push (Function.uncurry T.point) (fun _ => u) (v, x)

theorem incident_eq [Fintype A] (u : ℝ) (v : V) (x : Cell h) :
    T.incident u v x = ∑ c, ∑ t, if T.ends c t = v then T.amounts u c x else 0 := by
  unfold incident push
  rw [Fintype.sum_prod_type, sum_comm, sum_comm (s := (univ : Finset A))]
  apply sum_congr rfl
  intro t _
  have he := test_push T.edge (fun _ => u) (fun q => T.ends q.1 t = v ∧ q.2 = x)
  rw [Fintype.sum_prod_type] at he
  change (∑ c, ∑ z, if T.ends c t = v ∧ z = x then T.amounts u c z else 0) = _ at he
  simp only [ite_and, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true] at he
  refine (sum_congr rfl ?_).trans he.symm
  intro i _
  simp only [Function.uncurry_apply_pair, point, edge, Prod.mk.injEq, ite_and]
  congr! 2

theorem amount_le [Fintype A] (u : ℝ) (hu : 0 ≤ u) (c : A) (t : Bool) (x : Cell h) :
    T.amounts u c x ≤ T.incident u (T.ends c t) x := by
  let f c' t' := if T.ends c' t' = T.ends c t then T.amounts u c' x else 0
  have hf c' t' : 0 ≤ f c' t' := by
    unfold f
    split_ifs
    · exact push_nonneg _ _ (fun _ => hu) _
    · exact le_rfl
  rw [incident_eq]
  change _ ≤ ∑ c', ∑ t', f c' t'
  calc
    _ = f c t := (if_pos rfl).symm
    _ ≤ ∑ t', f c t' := single_le_sum (fun t' _ => hf c t') (mem_univ t)
    _ ≤ _ := single_le_sum (fun c' _ => sum_nonneg fun t' _ => hf c' t') (mem_univ c)

theorem sum_incident [Fintype A] (u : ℝ) (v : V) :
    (∑ c, ∑ t : Bool, if T.ends c t = v then ∑ x, T.amounts u c x else 0) =
    ∑ x, T.incident u v x := by
  simp_rw [incident_eq]
  rw [sum_comm (s := (univ : Finset (Cell h)))]
  apply sum_congr rfl
  intro c _
  rw [sum_comm (s := (univ : Finset (Cell h)))]
  simp only [sum_ite_irrel, sum_const_zero]

variable (base : V → ℕ) (hb : ∀ v, base v ≤ h) (π : Equiv.Perm (Cell h))

omit [Fintype U] in
include hb in
theorem contact_le (c : A) : contactDepth base T.ends c ≤ h := max_le (hb _) (hb _)

def link (i : U) : Link base T.ends :=
  prefixSite _ (T.contact_le base hb) π (T.edge i)

omit [Fintype U] in
theorem link_end (i : U) (t : Bool) :
    contactEnd base T.ends (T.link base hb π i) t = prefixSite base hb π (T.point i t) := rfl

theorem link_load [Fintype A] (u : ℝ) (z : Link base T.ends) :
    push (T.link base hb π) (fun _ => u) z =
      load (T.amounts u z.1) π (contactDepth base T.ends z.1) z.2 := by
  change push (prefixSite _ (T.contact_le base hb) π ∘ T.edge) _ _ = _
  rw [← push_comp]
  exact push_prefix _ (T.contact_le base hb) π (T.amounts u) z.1 z.2

end Demands
end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# A reset schedule for individual wire units

Transfer the exceptional load bound to actual demands. A contact between
good bases fits its predetermined capacity. Assign each old occurrence
to a leaf, preserving both endpoints of every such contact.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

variable {V A U : Type} {h a k : ℕ} [Fintype V] [Fintype U]

structure Schedule (T : Demands V A U h) (E : V → Finset V) (d : V → V → ℕ)
    (a k : ℕ) (l : V → Cell h → ℝ) (u g ε : ℝ) where
  base : V → ℕ
  π : Cell h ≃ₗ[ZMod 2] Cell h
  lo : ∀ v, a ≤ base v
  hi : ∀ v, base v ≤ h - k
  mean : ∀ v, (∑ x, l v x) ≤ (2 : ℝ) ^ (base v)
  drop : ∀ v w, w ∈ E v → base w ≤ base v + 8 * d v w
  count : (∑ v, (2 : ℝ) ^ (base v)) ≤ 2 * Fintype.card V * (2 : ℝ) ^ a + 4 * (∑ v, ∑ x, l v x)
  bad : badLoad E d base (contactDepth base T.ends) (contactEnd base T.ends)
          l (T.amounts u) g π.toEquiv ≤ ε * (∑ v, ∑ x, l v x)
  sizes : ∀ v x, 0 ≤ l v x ∧ l v x ≤ 1 / (2 : ℝ) ^ k
  mass : ∀ v x, T.incident u v x ≤ l v x
  block : a + k ≤ h
  width : 0 < u
  margin : 0 < g

namespace Schedule

variable {T : Demands V A U h} {E : V → Finset V} {d : V → V → ℕ}
variable {l : V → Cell h → ℝ} {u g ε : ℝ} (Z : Schedule T E d a k l u g ε)

theorem depth (v : V) : Z.base v ≤ h := (Z.hi v).trans (Nat.sub_le _ _)

abbrev baseOf := prefixSite Z.base Z.depth Z.π.toEquiv
abbrev link := T.link Z.base Z.depth Z.π.toEquiv
abbrev mark := ResetSplit E d Z.base l Z.π.toEquiv
abbrev leaf := leafSite Z.mark Z.π.toEquiv
abbrev outlet := outLeaf Z.base T.ends Z.depth

def capacity (c : A) := Packing.mean (T.amounts u c) (contactDepth Z.base T.ends c) + 1 / g
def failed := BadBase E d Z.base (contactDepth Z.base T.ends) (contactEnd Z.base T.ends)
  l (T.amounts u) g Z.π.toEquiv
def good (i : U) := ∀ t : Bool, ¬Z.failed (Z.baseOf (T.point i t))

theorem capacity_pos (c : A) : 0 < Z.capacity c := by
  have hpos x : 0 ≤ T.amounts u c x := push_nonneg _ _ (fun _ => Z.width.le) _
  exact add_pos_of_nonneg_of_pos (div_nonneg (sum_nonneg fun x _ => hpos x) (by positivity))
    (one_div_pos.mpr Z.margin)

theorem routes (i : U) (hi : Z.good i) (t : Bool) :
    Z.leaf (T.point i t) = Z.outlet (Z.link i) t := by
  have hn := hi t
  have he := good_leaf E d Z.base l Z.π.toEquiv _ _ (T.amounts u) g _ _ hn
  exact leafSite_prefix _ _ _ _ _ he

theorem at_leaf (z : Site V h) : push Z.leaf (Function.uncurry l) z ≤ 2 := by
  obtain ⟨hm, hl, _⟩ := reset_leaves E d Z.base l Z.π.toEquiv (by have := Z.block; omega)
    Z.hi Z.drop (fun v x => (Z.sizes v x).2)
  exact leafSite_mass _ _ _ hm (fun v c h => (hl v c h).2.2.2.2) z

theorem at_link [Fintype A] (z : Link Z.base T.ends) :
    push Z.link (fun i => if Z.good i then u else 0) z ≤ Z.capacity z.1 := by
  by_cases hz : ∃ i, Z.link i = z ∧ Z.good i
  · obtain ⟨i, rfl, hi⟩ := hz
    refine (push_le_push _ (m := fun _ => u) (fun j => by split_ifs <;> first | rfl | exact Z.width.le) _).trans ?_
    rw [show push Z.link _ _ = _ from T.link_load Z.base Z.depth Z.π.toEquiv u (Z.link i)]
    exact le_of_not_gt fun hover => hi false (.inr ⟨Z.link i, false, hover, rfl⟩)
  · have he : push Z.link (fun i => if Z.good i then u else 0) z = 0 := by
      apply sum_eq_zero
      intro i _
      dsimp only
      split_ifs with h₁ h₂
      · exact (hz ⟨i, h₁, h₂⟩).elim
      · rfl
      · rfl
    exact he.trans_le (Z.capacity_pos _).le

/-- Charge each unit using an exceptional route to at least one failed endpoint. -/
theorem exceptional :
    (∑ i, if Z.good i then 0 else u) ≤ ε * (∑ v, ∑ x, l v x) := by
  let f := Z.baseOf ∘ Function.uncurry T.point
  have hv (z : Σ v, Cell (Z.base v)) : push f (fun _ => u) z ≤
      load (l z.1) Z.π.toEquiv (Z.base z.1) z.2 := by
    rw [show push f (fun _ => u) z = _ from (push_comp _ _ _ _).symm]
    refine (push_le_push _ (m := Function.uncurry l) (fun x => Z.mass x.1 x.2) _).trans_eq ?_
    exact push_prefix Z.base Z.depth Z.π.toEquiv l z.1 z.2
  calc
    _ ≤ ∑ q : U × Bool, if Z.failed (f q) then u else 0 := by
      rw [Fintype.sum_prod_type]
      apply sum_le_sum
      intro i _
      have hp t : 0 ≤ if Z.failed (f (i, t)) then u else 0 := by
        split_ifs <;> first | exact Z.width.le | rfl
      split_ifs with hi
      · exact sum_nonneg fun t _ => hp t
      · unfold good at hi
        push Not at hi
        obtain ⟨t, ht⟩ := hi
        have := single_le_sum (fun t _ => hp t) (mem_univ t)
        exact (if_pos ht).symm.trans_le this
    _ ≤ badLoad E d Z.base _ _ l (T.amounts u) g Z.π.toEquiv := by
      rw [← test_push f (fun _ => u)]
      apply sum_le_sum
      intro z _
      change (if Z.failed z then _ else 0) ≤ if Z.failed z then _ else 0
      split_ifs <;> first | exact hv z | rfl
    _ ≤ _ := Z.bad

end Schedule
end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# Reset routing over all groups at once

Each old contact carries named units on specified blocks. Active terminals,
layers and the mixer are chosen using all blocks. The allowable links
between terminals use only the contact means and the relative addresses.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

namespace Schedule

variable {V A U : Type} [Fintype V] [Fintype U] {h a k : ℕ}
variable {T : Demands V A U h} {E : V → Finset V} {d : V → V → ℕ}
variable {l : V → Cell h → ℝ} {u g ε : ℝ} (Z : Schedule T E d a k l u g ε)

abbrev Plugs (Y : ℕ) :=
  ∀ x, Slots (relBase a Z.base) T.ends (relHi a Z.depth) Z.capacity Y x ↪ Fin Y

abbrev Dispatch {Y : ℕ} (o : Z.Plugs Y) (w : ℕ) :=
  Delivery Z.leaf T.point Z.good Z.link Z.outlet (fun z => Z.capacity z.1)
    Y w (liftSlots a Z.lo o) (Function.uncurry l) u

theorem dispatch [Fintype A] {Y w : ℕ} (o : Z.Plugs Y) (hY : 0 < Y) (hw : 0 < w)
    (space : Y ^ 2 * w ≤ 2 ^ k) (unit : u ≤ 1 / (2 : ℝ) ^ k) : Nonempty (Z.Dispatch o w) := by
  have hy : 1 ≤ (Y : ℝ) := by exact_mod_cast hY
  have hw' : 1 ≤ (w : ℝ) := by exact_mod_cast hw
  have space' : (Y : ℝ) ^ 2 * w ≤ (2 : ℝ) ^ k := by exact_mod_cast space
  have uy : (Y : ℝ) ≤ (2 : ℝ) ^ k := by
    apply le_trans _ space'
    nlinarith [mul_nonneg (sq_nonneg (Y : ℝ)) (sub_nonneg.mpr hw')]
  have overhead : (Y : ℝ) ^ 2 * w * u ≤ 1 := calc
    _ ≤ (2 : ℝ) ^ k * u := mul_le_mul_of_nonneg_right space' Z.width.le
    _ ≤ _ := by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp unit
  apply deliver _ _ _ _ _ _ _ _ _ _ _ hY hw Z.width overhead Z.routes Z.at_leaf
  · rintro ⟨v, x⟩
    obtain ⟨hl, hh⟩ := Z.sizes v x
    exact ⟨hl, (mul_le_mul_of_nonneg_left uy hl).trans ((le_div_iff₀ (by positivity)).mp hh)⟩
  · exact fun p => Z.mass p.1 p.2
  · exact Z.at_link

end Schedule

/-- The only delay and degree assumptions on contacts are for the core.
Tether edges enter via the geometric budget, independent of their number. -/
theorem reset_schedule (Y w s : ℕ) (D ε : ℝ) (hY : 0 < Y) (hw : 0 < w)
    (hD : 0 < D) (hε : 0 < ε) (enough : 4 * (D * (2 : ℝ) ^ s) ≤ Y) :
    ∃ k, Y ^ 2 * w ≤ 2 ^ k ∧
    ∀ (V A U : Type) [Fintype V] [Fintype A] [Fintype U] (h a : ℕ), a + k ≤ h →
    ∀ (T : Demands V A U h) (E : V → Finset V) (d : V → V → ℕ) (l : V → Cell h → ℝ) (u : ℝ),
    (∀ t, ∑ v, (if t ∈ E v then 1 / (2 : ℝ) ^ (d v t) else 0) ≤ 1 / 2) →
    (∀ c t, T.ends c (!t) ∈ E (T.ends c t) ∧ 8 * d (T.ends c t) (T.ends c (!t)) ≤ s) →
    (∀ v, (∑ c, ∑ t : Bool, if T.ends c t = v then (1 : ℝ) else 0) ≤ D) →
    (∀ v x, 0 ≤ l v x ∧ l v x ≤ 1 / (2 : ℝ) ^ k) →
    0 < u → u ≤ 1 / (2 : ℝ) ^ k → (∀ v x, T.incident u v x ≤ l v x) →
    ∃ (Z : Schedule T E d a k l u (D * (2 : ℝ) ^ s) ε) (o : Z.Plugs Y),
      Nonempty (Z.Dispatch o w) := by
  obtain ⟨k, hk, hex⟩ := reset_bases (Y ^ 2 * w) s D ε hD hε
  have space : Y ^ 2 * w ≤ 2 ^ k := hk.trans Nat.lt_two_pow_self.le
  refine ⟨k, space, ?_⟩
  intro V A U _ _ _ h a ha T E d l u budget adj degree hl hu hu' inc
  have hy c x : 0 ≤ T.amounts u c x ∧ T.amounts u c x ≤ 1 / (2 : ℝ) ^ k :=
    ⟨push_nonneg _ _ (fun _ => hu.le) _,
      ((T.amount_le u hu.le c false x).trans (inc _ x)).trans (hl _ x).2⟩
  have hm v : (∑ c, ∑ t : Bool, if T.ends c t = v then ∑ x, T.amounts u c x else 0) ≤
      ∑ x, l v x := by
    rw [T.sum_incident]
    exact sum_le_sum (fun x _ => inc v x)
  obtain ⟨base, π, hb, drop, count, _, bad⟩ :=
    hex V A h a ha E d T.ends l (T.amounts u) budget adj degree hl hy hm
  let Z : Schedule T E d a k l u (D * (2 : ℝ) ^ s) ε :=
    ⟨base, π, fun v => (hb v).1, fun v => (hb v).2.1, fun v => (hb v).2.2, drop, count,
      bad, hl, inc, ha, hu, by positivity⟩
  have gap c t : contactDepth base T.ends c ≤ base (T.ends c t) + s := by
    obtain ⟨he, hs⟩ := adj c t
    have hx := (drop _ _ he).trans (Nat.add_le_add_left hs _)
    cases t <;> simp_all only [Bool.not_false, Bool.not_true, contactDepth] <;> omega
  let o : Z.Plugs Y := fun x => Classical.choice
    (relative_slots base T.ends Z.depth s D hD (fun c => ∑ x, T.amounts u c x)
      (fun c => sum_nonneg fun x _ => (hy c x).1) gap degree (fun v => (hm v).trans (hb v).2.2)
      enough a Z.lo x)
  exact ⟨Z, o, Z.dispatch o hY hw space hu'⟩

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# Applying the reset to a host graph

Count each oriented core contact separately. This costs a factor of two
in the degree, absorbed by using the tighter base-depth difference.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

variable {V U : Type} {h : ℕ}

abbrev CoreContact (C : V → Finset V) := {p : V × V // p.2 ∈ C p.1}

def unitEnds {C : V → Finset V} (c : CoreContact C) (t : Bool) :=
  if t then c.val.2 else c.val.1

def coreDemands {src dst : U → V} (ix : U → Cell h) {C : V → Finset V}
    (edge : ∀ i, dst i ∈ C (src i)) : Demands V (CoreContact C) U h :=
  ⟨unitEnds, fun i => ⟨(src i, dst i), edge i⟩, ix⟩

def resetDelay (C : V → Finset V) (Δ D : ℕ) (v z : V) :=
  4 * Nat.clog 2 (2 * if z ∈ C v then Δ else D)

def reserveCount (Δ : ℕ) := 2 * (Δ : ℝ) * (2 : ℝ) ^ (32 * Nat.clog 2 (2 * Δ))

private theorem reserve_le (Δ : ℕ) (hΔ : 0 < Δ) : reserveCount Δ ≤ coreBins Δ := by
  have : 1 ≤ Nat.clog 2 (2 * Δ) := Nat.clog_pos (by decide) (by omega)
  unfold reserveCount coreBins
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm 2 (Δ : ℝ), mul_assoc, ← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (Nat.cast_nonneg _)

private theorem unitEnds_mem {C : V → Finset V} (cs : ∀ v w, w ∈ C v → v ∈ C w)
    (c : CoreContact C) (t : Bool) :
    unitEnds c (!t) ∈ C (unitEnds c t) := by
  cases t
  · exact c.2
  · exact cs _ _ c.2

private theorem degree_core [Fintype V] (C : V → Finset V)
    (cs : ∀ v w, w ∈ C v → v ∈ C w) (v : V) :
    (∑ c : CoreContact C, ∑ t : Bool, if unitEnds c t = v then (1 : ℝ) else 0) ≤
      2 * (C v).card := by
  have one (t : Bool) : (∑ c : CoreContact C, if unitEnds c t = v then (1 : ℝ) else 0) ≤
      (C v).card := by
    let f (c : {c : CoreContact C // unitEnds c t = v}) : C v :=
      ⟨unitEnds c.val (!t), by simpa only [c.2] using unitEnds_mem cs c.val t⟩
    have inj : Function.Injective f := by
      intro c d he
      have h₁ : unitEnds c.val (!t) = unitEnds d.val (!t) := congrArg Subtype.val he
      have h₂ := c.2.trans d.2.symm
      refine Subtype.ext (Subtype.ext ?_)
      cases t
      · exact Prod.ext h₂ h₁
      · exact Prod.ext h₁ h₂
    rw [sum_boole, ← Fintype.card_subtype, Nat.cast_le, ← Fintype.card_coe]
    exact Fintype.card_le_of_injective f inj
  rw [sum_comm]
  simpa using sum_le_sum (s := univ) (fun t _ => one t)

theorem core_schedule (Y w Δ : ℕ) (ε : ℝ) (hY : 0 < Y) (hw : 0 < w)
    (hΔ : 0 < Δ) (hε : 0 < ε) (enough : 4 * coreBins Δ ≤ Y) :
    ∃ k, Y ^ 2 * w ≤ 2 ^ k ∧
    ∀ (V U : Type) [Fintype V] [Fintype U] (h a D : ℕ), a + k ≤ h → Δ ≤ D →
    ∀ (N C : V → Finset V) (src dst : U → V) (ix : U → Cell h) (edge : ∀ i, dst i ∈ C (src i)),
    (∀ v z, z ∈ N v → v ∈ N z) → (∀ v z, z ∈ C v → v ∈ C z) →
    (∀ v, C v ⊆ N v) → (∀ v, (N v).card ≤ D) → (∀ v, (C v).card ≤ Δ) →
    ∀ (l : V → Cell h → ℝ) (u : ℝ), (∀ v x, 0 ≤ l v x ∧ l v x ≤ 1 / (2 : ℝ) ^ k) →
    0 < u → u ≤ 1 / (2 : ℝ) ^ k → (∀ v x, (coreDemands ix edge).incident u v x ≤ l v x) →
    ∃ (Z : Schedule (coreDemands ix edge) N (resetDelay C Δ D) a k l u (reserveCount Δ) ε)
      (o : Z.Plugs Y), Nonempty (Z.Dispatch o w) := by
  have en : 4 * reserveCount Δ ≤ (Y : ℝ) :=
    (mul_le_mul_of_nonneg_left (reserve_le Δ hΔ) (by norm_num)).trans (by exact_mod_cast enough)
  obtain ⟨k, hk, exe⟩ := reset_schedule Y w (32 * Nat.clog 2 (2 * Δ)) (2 * Δ) ε
    hY hw (by positivity) hε en
  refine ⟨k, hk, ?_⟩
  intro V U _ _ h a D ha hD N C src dst ix edge ns cs sub ndeg cdeg l u hl hu hu' inc
  refine exe V _ U h a ha (coreDemands ix edge) N (resetDelay C Δ D) l u
    (edge_weight_sum N C Δ D 4 hΔ (hΔ.trans_le hD) ns cs ndeg cdeg (by decide)) ?_ ?_ hl hu hu' inc
  · intro c t
    have hm := unitEnds_mem cs c t
    exact ⟨sub _ hm, by simp only [resetDelay, coreDemands, hm, ite_true]; omega⟩
  · exact fun v => (degree_core C cs v).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (cdeg v)) (by norm_num))

/-- Every schedule with the stated margin admits relative reservations,
including the schedule elected by the integer controller. -/
theorem Schedule.reserve {V U : Type} [Fintype V] [Fintype U] {h a k Δ D Y : ℕ}
    {N C : V → Finset V} {src dst : U → V} {ix : U → Cell h}
    {edge : ∀ i, dst i ∈ C (src i)} {l : V → Cell h → ℝ} {u g ε : ℝ}
    (Z : Schedule (coreDemands ix edge) N (resetDelay C Δ D) a k l u g ε)
    (cs : ∀ v z, z ∈ C v → v ∈ C z) (sub : ∀ v, C v ⊆ N v)
    (hΔ : 0 < Δ) (deg : ∀ v, (C v).card ≤ Δ) (enough : 4 * coreBins Δ ≤ Y)
    (margin : g = reserveCount Δ) (x : Site V (h - a)) :
    Nonempty (Slots (relBase a Z.base) unitEnds (relHi a Z.depth) Z.capacity Y x ↪ Fin Y) := by
  subst g
  let s := 32 * Nat.clog 2 (2 * Δ)
  let T := coreDemands ix edge
  have gap c t : contactDepth Z.base T.ends c ≤ Z.base (T.ends c t) + s := by
    have he := unitEnds_mem cs c t
    have hx := Z.drop _ _ (sub _ he)
    simp only [resetDelay, he, ite_true] at hx
    cases t <;> simp only [Bool.not_false, Bool.not_true, contactDepth, T, coreDemands, s] at * <;> omega
  have mass v : (∑ c, ∑ t : Bool, if T.ends c t = v then ∑ x, T.amounts u c x else 0) ≤
      (2 : ℝ) ^ (Z.base v) := by
    rw [T.sum_incident]
    exact (sum_le_sum (fun x _ => Z.mass v x)).trans (Z.mean v)
  have en : 4 * reserveCount Δ ≤ (Y : ℝ) :=
    (mul_le_mul_of_nonneg_left (reserve_le Δ hΔ) (by norm_num)).trans (by exact_mod_cast enough)
  exact relative_slots Z.base T.ends Z.depth s (2 * Δ) (by positivity) (fun c => ∑ x, T.amounts u c x)
    (fun c => sum_nonneg fun x _ => push_nonneg _ _ (fun _ => Z.width.le) _)
    gap (fun v => (degree_core C cs v).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (deg v)) (by norm_num))) mass en a Z.lo x

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# Geometry of reset terminals

An absolute leaf address splits into a group index and a site in the
common host. Contacts within a group respect the corresponding host
adjacencies, using the smaller bound on core contacts.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

variable {V : Type} {h : ℕ}

def Site.group (a : ℕ) (p : Site V h) : Cell a :=
  if ha : a ≤ p.depth then ancestor ha p.2.2 else 0

theorem Site.group_drop {a : ℕ} {p q : Site V h} (hp : a ≤ p.depth) (hq : a ≤ q.depth)
    (e : p.group a = q.group a) (d : p.drop a = q.drop a) : p = q := by
  exact Site.drop_injective a hp hq (by simpa [Site.group, hp, hq] using e) d

variable [Fintype V] {A U : Type} [Fintype U] {a k : ℕ}
variable {T : Demands V A U h} {N : V → Finset V} {d : V → V → ℕ}
variable {l : V → Cell h → ℝ} {u g ε : ℝ}

namespace Schedule
variable (Z : Schedule T N d a k l u g ε)

theorem leaf_depth (p : V × Cell h) : a ≤ (Z.leaf p).depth := by
  obtain ⟨mem, bound, _⟩ := reset_leaves N d Z.base l Z.π.toEquiv
    (by have := Z.block; omega) Z.hi Z.drop (fun v x => (Z.sizes v x).2)
  exact (Z.lo p.1).trans (bound _ _ (mem p.1 p.2)).1

def group (x : Cell h) : Cell a := ancestor (by have := Z.block; omega) (Z.π x)

theorem leaf_group (p : V × Cell h) : (Z.leaf p).group a = Z.group p.2 := by
  rw [Site.group, dif_pos (Z.leaf_depth p)]
  rfl

theorem group_end (e : U) (t : Bool) :
    (Z.leaf (T.point e t)).group a = Z.group (T.ix e) := Z.leaf_group _

theorem leaf_gap {v z : V} (hz : z ∈ N v) (x : Cell h) :
    (Z.leaf (z, x)).depth ≤ (Z.leaf (v, x)).depth + 16 * d v z := by
  obtain ⟨_, _, gap⟩ := reset_leaves N d Z.base l Z.π.toEquiv
    (by have := Z.block; omega) Z.hi Z.drop (fun v x => (Z.sizes v x).2)
  exact gap v z hz (Z.π x)

theorem leaf_near {C : V → Finset V} {Δ D : ℕ}
    (Z : Schedule T N (resetDelay C Δ D) a k l u g ε)
    {P : V → Finset V} {L : ℕ} (sym : ∀ v z, z ∈ P v → v ∈ P z)
    (sub : ∀ v, P v ⊆ N v) (bound : ∀ v z, z ∈ P v → (if z ∈ C v then Δ else D) ≤ L)
    {v z : V} (hz : z ∈ P v) (x : Cell h) :
    (Z.leaf (z, x)).drop a ∈ near P L ((Z.leaf (v, x)).drop a) := by
  apply drop_near
  have gap v z (he : z ∈ P v) :
      (Z.leaf (z, x)).depth ≤ (Z.leaf (v, x)).depth + 64 * Nat.clog 2 (2 * L) := by
    have hm := Z.leaf_gap (sub v he) x
    have hs := Nat.clog_mono_right 2 (Nat.mul_le_mul_left 2 (bound v z he))
    refine hm.trans (Nat.add_le_add_left ?_ _)
    unfold resetDelay
    omega
  exact (mem_near _ _ _ _).mpr (.inr ⟨hz, ⟨_, leafSite_contains _ _ _, leafSite_contains _ _ _⟩,
    gap z v (sym _ _ hz), gap v z hz⟩)

end Schedule

/-- All terminals of possible neighboring leaves are eligible. -/
def terminalNear (P : V → Finset V) (L Y : ℕ) (x : Site V h × Fin Y) :=
  near P L x.1 ×ˢ (univ : Finset (Fin Y))

theorem terminal_symm {P : V → Finset V} (sym : ∀ v z, z ∈ P v → v ∈ P z)
    (L Y : ℕ) (x y : Site V h × Fin Y) (hy : y ∈ terminalNear P L Y x) :
    x ∈ terminalNear P L Y y :=
  mem_product.mpr ⟨near_symm sym _ _ _ (mem_product.mp hy).1, mem_univ _⟩

def terminalWidth (L Y : ℕ) := (4 * L) ^ 300 * Y

theorem terminal_card (P : V → Finset V) (L Y : ℕ) (hL : 0 < L) (deg : ∀ v, (P v).card ≤ L)
    (x : Site V h × Fin Y) : (terminalNear P L Y x).card ≤ terminalWidth L Y := by
  rw [terminalNear, card_product, card_univ, Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (near_card _ _ hL deg _)

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Packing.TetherHost -/
section
/-!
# Balanced binary trees gathering a fixed set of ports

Heap position zero is unused. The root has room for an outside
connection and each leaf can connect to a port.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Packing.Tree
open Finset

abbrev Node (w : ℕ) := Fin (2 ^ (Nat.clog 2 w + 1))

variable {w : ℕ}

def root (w : ℕ) : Node w := ⟨1, by
  have := Nat.one_le_pow (Nat.clog 2 w) 2 (by decide)
  rw [Nat.pow_succ]; omega⟩

def tip (j : Fin w) : Node w := ⟨2 ^ Nat.clog 2 w + j.val, by
  have := Nat.le_pow_clog (by decide : 1 < 2) w
  rw [Nat.pow_succ]; omega⟩

theorem tip_injective : Function.Injective (tip (w := w)) := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem size (hw : 0 < w) : Fintype.card (Node w) ≤ 4 * w := by
  rw [Fintype.card_fin]
  by_cases he : w = 1
  · subst w; decide
  have h := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega : 1 < w)
  rw [Nat.pred_eq_sub_one] at h
  have hp := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < w)
  rw [show Nat.clog 2 w + 1 = (Nat.clog 2 w - 1) + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ]
  omega

def climb (j : Fin w) (k : ℕ) : Node w :=
  ⟨(tip j).val / 2 ^ k, (Nat.div_le_self _ _).trans_lt (tip j).isLt⟩

@[simp] theorem climb_zero (j : Fin w) : climb j 0 = tip j := by ext; simp [climb]

@[simp] theorem climb_top (j : Fin w) : climb j (Nat.clog 2 w) = root w := by
  apply Fin.ext
  have h := Nat.le_pow_clog (by decide : 1 < 2) w
  unfold climb tip root
  simp only
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

private theorem climb_step (j : Fin w) (k : ℕ) :
    (climb j (k + 1)).val = (climb j k).val / 2 := by
  simp only [climb, Nat.pow_succ, Nat.div_div_eq_div_mul]

private theorem below (j : Fin w) {k : ℕ} (hk : k < Nat.clog 2 w) : 1 < (climb j k).val := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hk)
  rw [Nat.pow_succ] at h
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2))).mpr
  simp only [tip]
  omega

theorem climb_injective (j : Fin w) :
    Function.Injective (fun k : Fin (Nat.clog 2 w + 1) => climb j k.val) := by
  apply StrictAnti.injective
  intro a b hab
  have hh := below j (by omega : a.val < Nat.clog 2 w)
  change (climb j b.val).val < (climb j a.val).val
  refine lt_of_le_of_lt (b := (climb j (a.val + 1)).val) ?_ ?_
  · exact Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_pos (by decide))
  · rw [climb_step]; omega

def adj (p : Node w) : Finset (Node w) := univ.filter fun q =>
  (1 < p.val ∧ q.val = p.val / 2) ∨ (1 < q.val ∧ p.val = q.val / 2)

theorem adj_symm {p q : Node w} (hq : q ∈ adj p) : p ∈ adj q := by
  simpa only [adj, mem_filter, mem_univ, true_and, or_comm] using hq

theorem climb_adj (j : Fin w) {k : ℕ} (hk : k < Nat.clog 2 w) :
    climb j (k + 1) ∈ adj (climb j k) := by
  exact mem_filter.mpr ⟨mem_univ _, .inl ⟨below j hk, climb_step j k⟩⟩

theorem degree (p : Node w) :
    (adj p).card + (if p = root w then 1 else 0) +
      (if 2 ^ Nat.clog 2 w ≤ p.val then 1 else 0) ≤ 3 := by
  let parents : Finset ℕ := if p = root w then ∅ else {p.val / 2}
  let children : Finset ℕ := if 2 ^ Nat.clog 2 w ≤ p.val then ∅ else {2 * p.val, 2 * p.val + 1}
  have sub : (adj p).image Fin.val ⊆ parents ∪ children := by
    rintro _ h
    obtain ⟨q, hq, rfl⟩ := mem_image.mp h
    rcases (mem_filter.mp hq).2 with ⟨hp, he⟩ | ⟨_, he⟩
    · have hn : p ≠ root w := by intro e; simp [e, root] at hp
      exact mem_union_left _ (by simp [parents, hn, he])
    · have hb : q.val < 2 ^ Nat.clog 2 w * 2 := q.isLt
      have hn : ¬2 ^ Nat.clog 2 w ≤ p.val := by omega
      apply mem_union_right
      simp only [children, if_neg hn, mem_insert, mem_singleton]
      omega
  have hc := (card_le_card sub).trans (card_union_le parents children)
  rw [card_image_of_injective _ Fin.val_injective] at hc
  unfold parents children at hc
  have hb : ({2 * p.val, 2 * p.val + 1} : Finset ℕ).card ≤ 2 := card_le_two
  split_ifs at hc ⊢ <;> simp only [card_empty, card_singleton] at hc <;> omega

end OAI.LinearAlgebra.MatrixExponent.Packing.Tree
end

/-! # A fixed contact tree at each terminal -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Detour
open Finset
open scoped Classical

abbrev Hub (X : Type) (w : ℕ) := X ⊕ (X × Tree.Node w)

structure Switch (X : Type) (w : ℕ) where
  near : X → Finset X
  sym : ∀ x y, y ∈ near x → x ∈ near y
  pin : ∀ x, ↥(near x) ↪ Fin w

variable {X : Type} {w : ℕ}

def owner : Hub X w → X := Sum.elim id Prod.fst

def switch (N : X → Finset X) (sym : ∀ x y, y ∈ N x → x ∈ N y)
    (deg : ∀ x, (N x).card ≤ w) : Switch X w where
  near := N
  sym := sym
  pin x := Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using deg x))

namespace Switch
variable [Fintype X] (sw : Switch X w)

private def links (x : X) (p : Tree.Node w) : Finset (X × Tree.Node w) :=
  univ.filter fun q => ∃ h : q.1 ∈ sw.near x,
    Tree.tip (sw.pin x ⟨q.1, h⟩) = p ∧ Tree.tip (sw.pin q.1 ⟨x, sw.sym _ _ h⟩) = q.2

private theorem links_card (x : X) (p : Tree.Node w) :
    (sw.links x p).card ≤ if 2 ^ Nat.clog 2 w ≤ p.val then 1 else 0 := by
  split_ifs with h
  · apply card_le_one.mpr
    rintro ⟨y, q⟩ hy ⟨z, r⟩ hz
    obtain ⟨_, h₁, h₂⟩ := (mem_filter.mp hy).2
    obtain ⟨_, h₃, h₄⟩ := (mem_filter.mp hz).2
    have he : y = z := congrArg Subtype.val ((sw.pin x).injective
      (Tree.tip_injective (h₁.trans h₃.symm)))
    subst z
    exact Prod.ext rfl (h₂.symm.trans h₄)
  · apply Nat.le_of_eq
    rw [card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨_, he, _⟩ := (mem_filter.mp hq).2
    apply h
    rw [← he]
    exact Nat.le_add_right _ _

def adj : Hub X w → Finset (Hub X w)
  | .inl x => {.inr (x, Tree.root w)}
  | .inr (x, p) =>
    ((Tree.adj p).image (fun q => .inr (x, q)) ∪ if p = Tree.root w then {.inl x} else ∅) ∪
      (sw.links x p).image Sum.inr

@[simp] theorem adj_outer (x : X) : sw.adj (.inl x) = {.inr (x, Tree.root w)} := rfl

theorem adj_inner (x : X) {p q : Tree.Node w} (h : q ∈ Tree.adj p) :
    Sum.inr (x, q) ∈ sw.adj (.inr (x, p)) :=
  mem_union_left _ (mem_union_left _ (mem_image_of_mem _ h))

theorem adj_bridge (x y : X) (h : y ∈ sw.near x) :
    Sum.inr (y, Tree.tip (sw.pin y ⟨x, sw.sym _ _ h⟩)) ∈
      sw.adj (.inr (x, Tree.tip (sw.pin x ⟨y, h⟩))) :=
  mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, h, rfl, rfl⟩))

theorem adj_symm (p q : Hub X w) (hq : q ∈ sw.adj p) : p ∈ sw.adj q := by
  rcases p with x | ⟨x, p⟩
  · have := mem_singleton.mp hq
    subst q
    simp [adj]
  rcases mem_union.mp hq with h | h
  · rcases mem_union.mp h with h | h
    · obtain ⟨r, hr, rfl⟩ := mem_image.mp h
      exact sw.adj_inner x (Tree.adj_symm hr)
    · split_ifs at h with hp
      · rw [mem_singleton.mp h, hp]
        exact mem_singleton_self _
      · simp at h
  · obtain ⟨⟨y, r⟩, hy, rfl⟩ := mem_image.mp h
    obtain ⟨he, hp, hr⟩ := (mem_filter.mp hy).2
    change Tree.tip _ = r at hr
    rw [← hp, ← hr]
    exact sw.adj_bridge y x (sw.sym _ _ he)

theorem adj_degree (p : Hub X w) : (sw.adj p).card ≤ 3 := by
  rcases p with x | ⟨x, p⟩
  · simp
  refine le_trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) card_image_le))
    (le_trans ?_ (Tree.degree p))
  refine Nat.add_le_add (Nat.add_le_add card_image_le ?_) (sw.links_card _ _)
  split_ifs <;> simp

end Switch
end OAI.LinearAlgebra.MatrixExponent.Packing.Detour
end

/-!
# Bounded-degree host for tether restoration

Give each parked frozen member a private splitting tree. Its leaves
are outlets. The outlets and the old core use a common contact switch.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Tether
open Finset
open scoped Classical

abbrev End (V : Type) (r s : ℕ) := V ⊕ ((V × Fin r) × Tree.Node s)
abbrev Host (V : Type) (r s w : ℕ) := Detour.Hub (End V r s) w

variable {V : Type} {r s w : ℕ}

def core (v : V) : Host V r s w := .inl (.inl v)
def member (x : V × Fin r) : Host V r s w := .inl (.inr (x, Tree.root s))

def near (N : V → Finset V) (r s : ℕ) : End V r s → Finset (End V r s)
  | .inl v => ((N v ×ˢ univ) ×ˢ univ).image Sum.inr
  | .inr p => (N p.1.1).image Sum.inl

theorem near_symm (N : V → Finset V) (hn : ∀ v u, u ∈ N v → v ∈ N u)
    (v u : End V r s) (h : u ∈ near N r s v) : v ∈ near N r s u := by
  rcases v with v | ⟨⟨v, i⟩, j⟩ <;> rcases u with u | ⟨⟨u, k⟩, l⟩ <;>
    simp [near] at h ⊢ <;> exact hn _ _ h

def width (D r s : ℕ) := D * (r + 1) * 2 ^ (Nat.clog 2 s + 1)

theorem near_card (N : V → Finset V) (D : ℕ) (hd : ∀ v, (N v).card ≤ D) (v : End V r s) :
    (near N r s v).card ≤ width D r s := by
  cases v with
  | inl v =>
    refine card_image_le.trans ?_
    simp only [card_product, card_univ, Fintype.card_fin, width]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (hd v) (Nat.le_succ r))
  | inr v =>
    refine card_image_le.trans ((hd v.1.1).trans ?_)
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))

private def branches (C : V → Finset V) : End V r s → Finset (End V r s)
  | .inl v => (C v).image Sum.inl
  | .inr (x, p) => (Tree.adj p).image fun q => .inr (x, q)

private theorem branches_symm (C : V → Finset V) (hs : ∀ v u, u ∈ C v → v ∈ C u)
    (v u : End V r s) (he : u ∈ branches C v) : v ∈ branches C u := by
  rcases v with v | ⟨x, p⟩
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp he
    exact mem_image_of_mem _ (hs _ _ hu)
  · obtain ⟨q, hq, rfl⟩ := mem_image.mp he
    exact mem_image_of_mem _ (Tree.adj_symm hq)

variable [Fintype V] (sw : Detour.Switch (End V r s) w) (C : V → Finset V)

def adj (z : Host V r s w) : Finset (Host V r s w) :=
  sw.adj z ∪ match z with
    | .inl x => (branches C x).image Sum.inl
    | .inr _ => ∅

theorem adj_symm (hs : ∀ v u, u ∈ C v → v ∈ C u) (z z' : Host V r s w)
    (h : z' ∈ adj sw C z) : z ∈ adj sw C z' := by
  rcases mem_union.mp h with h | h
  · exact mem_union_left _ (sw.adj_symm _ _ h)
  cases z with
  | inr _ => simp at h
  | inl x =>
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h
    exact mem_union_right _ (mem_image_of_mem _ (branches_symm C hs _ _ hy))

theorem adj_degree (hC : ∀ v, (C v).card ≤ 3) (z : Host V r s w) :
    (adj sw C z).card ≤ 4 := by
  cases z with
  | inr v =>
    simpa only [adj, union_empty] using (sw.adj_degree (.inr v)).trans (by decide : 3 ≤ 4)
  | inl x =>
    have h : (branches C x).card ≤ 3 := by
      rcases x with v | ⟨u, p⟩
      · exact card_image_le.trans (hC v)
      · have := Tree.degree p
        exact card_image_le.trans (by omega)
    exact (card_union_le _ _).trans (Nat.add_le_add (by simp) (card_image_le.trans h))

theorem core_adj {v u : V} (hu : u ∈ C v) : core u ∈ adj sw C (core v) :=
  mem_union_right _ (mem_image_of_mem _ (mem_image_of_mem _ hu))

theorem branch_adj (x : V × Fin r) {p q : Tree.Node s} (hq : q ∈ Tree.adj p) :
    Sum.inl (.inr (x, q)) ∈ adj sw C (.inl (.inr (x, p))) :=
  mem_union_right _ (mem_image_of_mem _ (mem_image_of_mem _ hq))

theorem size : Fintype.card (Host V r s w) =
    Fintype.card V * (1 + r * 2 ^ (Nat.clog 2 s + 1)) * (1 + 2 ^ (Nat.clog 2 w + 1)) := by
  simp only [Host, Detour.Hub, End, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Nat.mul_add, Nat.mul_one, Nat.mul_assoc]

end OAI.LinearAlgebra.MatrixExponent.Packing.Tether
end

/-! # One programmable trivalent permutation network -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

/-- Exterior positions and the two ends of every internal edge. -/
abbrev RotorEnd (Y w : ℕ) (E : Type) := (Bool × Fin Y × Fin w) ⊕ E ⊕ E

/-- The graph and port locations are independent of the permutation. -/
structure Rotor (F : Type) [Field F] (Y w : ℕ) where
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  pos : RotorEnd Y w E → V
  degree : ∀ v, Fintype.card {q // pos q = v} ≤ 3
  packet : ∀ σ : Equiv.Perm (Fin Y), Spectral.Packet F
    (fun p : Fin Y × Fin w => (pos (.inl (false, p)), pos (.inl (true, σ p.1, p.2))))
    (fun _ : Unit => fun e : E => (pos (.inr (.inl e)), pos (.inr (.inr e))))

attribute [instance] Rotor.fv Rotor.fe

namespace Rotor
variable {F : Type} [Field F] {Y w : ℕ} (R : Rotor F Y w)

def port (side : Bool) (i : Fin Y) (j : Fin w) : R.V := R.pos (.inl (side, i, j))

def edge (e : R.E) : R.V × R.V := (R.pos (.inr (.inl e)), R.pos (.inr (.inr e)))

/-- Fix the tags of a single permutation verifier, without adding vertices. -/
theorem of_tag {k m : ℕ}
    (h : Net F (Tagged.inputs k (word w)) .unit (Tagged.tag F k (word w)) m) :
    ∃ R : Rotor F (2 ^ k) w, Fintype.card R.V = m ∧ 2 * Fintype.card R.E ≤ 3 * m := by
  obtain ⟨G, eval, tri, size⟩ := h.diagram
  obtain ⟨p, prog⟩ := tag_program F k w
  let embed : RotorEnd (2 ^ k) w G.E → G.End
    | .inl q => .inl (.inl (p q))
    | .inr (.inl e) => .inl (.inr e)
    | .inr (.inr e) => .inr (.inr e)
  have inj : Function.Injective embed := by
    rintro (q | e | e) (z | f | f) he <;> simp [embed] at he ⊢ <;> exact he
  let pos := G.station ∘ embed
  have degree (v : G.V) : Fintype.card {q // pos q = v} ≤ 3 := by
    let f : {q // pos q = v} → {e // G.station e = v} := fun q => ⟨embed q.val, q.property⟩
    have hi : Function.Injective f := fun _ _ he => Subtype.ext (inj (congrArg Subtype.val he))
    exact (Fintype.card_le_of_injective f hi).trans ((G.degree v).le.trans (tri v))
  have packet (σ : Equiv.Perm (Fin (2 ^ k))) : Spectral.Packet F
      (fun t : Fin (2 ^ k) × Fin w => (pos (.inl (false, t)), pos (.inl (true, σ t.1, t.2))))
      (fun _ : Unit => fun e : G.E => (pos (.inr (.inl e)), pos (.inr (.inr e)))) := by
    obtain ⟨cfg, local_cfg, exact_cfg⟩ := prog σ
    refine ⟨fun _ v x y z => G.vertex (cfg x y) () z v, ?_, ?_⟩
    · intro _ v x y z x' y' z' hx hy hz
      apply G.local_weight
      · rintro (i | e) hi
        · exact local_cfg x y x' y' i (fun t ht => hx t (by simpa [pos, embed, ht, Diagram.station] using hi))
            (fun t ht => hy t (by simpa [pos, embed, ht, Diagram.station] using hi))
        · exact hz e (.inl hi)
      · rintro (i | e) hi
        · exact i.elim
        · exact hz e (.inr hi)
    · intro x y
      rw [Fintype.sum_unique]
      change _ = G.eval (cfg x y) ()
      rw [eval, exact_cfg]
  refine ⟨⟨G.V, G.E, pos, degree, packet⟩, size, ?_⟩
  have := G.cost_trivalent tri
  rw [G.cost_eq, size] at this
  change 2 * Fintype.card G.E ≤ 3 * m
  omega

end Rotor
end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# Deploying simultaneous permutation layers

All copies use the same hardware. Each active port has
its own wire along the paths joining the terminals to the programmed
network. Both ends of unused port are pinned.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Rotor
open Spectral
open scoped Classical

variable {F : Type} [Field F] {Y w n : ℕ} (R : Rotor F Y w)

abbrev Hardware := R.V ⊕ (Bool × Fin Y × Tree.Node w)

def root (t : Bool) (i : Fin Y) : R.Hardware := .inr (t, i, Tree.root w)

/-- Walk from a network port to its gathering-tree root. -/
def walk (t : Bool) (i : Fin Y) (j : Fin w) : ℕ → R.Hardware
  | 0 => .inl (R.port t i j)
  | k + 1 => .inr (t, i, Tree.climb j k)

@[simp] theorem walk_top (t : Bool) (i : Fin Y) (j : Fin w) :
    R.walk t i j (Nat.clog 2 w + 1) = R.root t i := by simp [walk, root]

variable {A : Type} [Fintype A]

abbrev PathEdge (w : ℕ) (A : Type) := Fin (Nat.clog 2 w + 1) × A
abbrev LayerEdge (n : ℕ) := Σ _ : Fin n, R.E
abbrev Supply (A : Type) (n : ℕ) := PathEdge w A ⊕ R.LayerEdge n ⊕ PathEdge w A

def pathEdge (t : Bool) (p : A → Fin Y) (lane : A → Fin n × Fin w)
    (e : PathEdge w A) : R.Hardware × R.Hardware :=
  let f := R.walk t (p e.2) (lane e.2).2
  (f e.1.val, f (e.1.val + 1))

def layerEdge (e : R.LayerEdge n) : R.Hardware × R.Hardware :=
  (.inl (R.edge e.2).1, .inl (R.edge e.2).2)

def supply (p q : A → Fin Y) (lane : A → Fin n × Fin w) :
    R.Supply A n → R.Hardware × R.Hardware :=
  Sum.elim (R.pathEdge false p lane) (Sum.elim R.layerEdge (R.pathEdge true q lane))

def layerRule (p q : A → Fin Y) (σ : Fin n → Equiv.Perm (Fin Y))
    (lane : A → Fin n × Fin w)
    (inj : Function.Injective (fun a => (p a, lane a)))
    (route : ∀ a, σ (lane a).1 (p a) = q a) :
    Packet.Rule F (fun a : A =>
      (R.walk false (p a) (lane a).2 0, R.walk true (q a) (lane a).2 0))
      (fun _ : Unit => R.layerEdge (n := n)) := by
  let embed (a : A) : Σ _ : Fin n, Fin Y × Fin w :=
    ⟨(lane a).1, p a, (lane a).2⟩
  have he : Function.Injective embed := by
    intro a b hab
    simp only [embed, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at hab
    exact inj (Prod.ext hab.2.1 (Prod.ext hab.1 hab.2.2))
  let h := Packet.Rule.parallel_one (fun t : Fin n => (R.packet (σ t)).rule)
  have h' := (h.select ⟨embed, he⟩).place (fun t => (Sum.inl t.2 : R.Hardware))
  refine h'.congr ?_ rfl
  funext i
  simp only [Packet.parallelDemand, Function.Embedding.coeFn_mk, embed, route, walk, port]

def treeRule (p : A → Fin Y) (lane : A → Fin n × Fin w) (t : Bool) :
    Packet.Rule F (fun a : A => (R.walk t (p a) (lane a).2 0, R.root t (p a)))
      (fun _ : Unit => R.pathEdge t p lane) := by
  let hp := Packet.Rule.path F (fun k (a : A) => R.walk t (p a) (lane a).2 k)
    (Nat.clog 2 w + 1)
  exact hp.congr (by simp only [walk_top]) rfl

/-- Each named unit is carried from its input terminal to its assigned
output terminal by an exact one-term packet. -/
def deployRule (p q : A → Fin Y) (σ : Fin n → Equiv.Perm (Fin Y))
    (lane : A → Fin n × Fin w)
    (inj : Function.Injective (fun a => (p a, lane a)))
    (route : ∀ a, σ (lane a).1 (p a) = q a) :
    Packet.Rule F (fun a : A => (R.root false (p a), R.root true (q a)))
      (fun _ : Unit => R.supply p q lane) :=
  (R.treeRule p lane false).reverse.series
    ((R.layerRule p q σ lane inj route).series (R.treeRule q lane true))

end OAI.LinearAlgebra.MatrixExponent.Packing.Rotor
end

/-!
# Common support of a rotor and its gathering trees

The support leaves one free connection at every root. It does not
depend on the demand, layer count, port assignment or permutation.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Rotor
open Finset
open scoped Classical

variable {F : Type} [Field F] {Y w n : ℕ} (R : Rotor F Y w)

private def opposite : RotorEnd Y w R.E → R.Hardware
  | .inl (t, i, j) => .inr (t, i, Tree.tip j)
  | .inr (.inl e) => .inl (R.edge e).2
  | .inr (.inr e) => .inl (R.edge e).1

def support : R.Hardware → Finset R.Hardware
  | .inl v => (univ.filter fun e => R.pos e = v).image R.opposite
  | .inr (t, i, p) =>
    ((Tree.adj p).image fun q => Sum.inr (t, i, q)) ∪
    ((univ.filter fun j => Tree.tip j = p).image fun j => Sum.inl (R.port t i j))

private theorem neighbor (e : RotorEnd Y w R.E) : R.opposite e ∈ R.support (.inl (R.pos e)) :=
  mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩

theorem support_symm {v u : R.Hardware} (hu : u ∈ R.support v) : v ∈ R.support u := by
  rcases v with v | ⟨t, i, p⟩
  · obtain ⟨e, he, rfl⟩ := mem_image.mp hu
    have h := (mem_filter.mp he).2
    subst v
    rcases e with ⟨t, i, j⟩ | e | e
    · exact mem_union_right _ (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)
    · exact R.neighbor (.inr (.inr e))
    · exact R.neighbor (.inr (.inl e))
  · rcases mem_union.mp hu with h | h
    · obtain ⟨q, hq, rfl⟩ := mem_image.mp h
      exact mem_union_left _ (mem_image.mpr ⟨p, Tree.adj_symm hq, rfl⟩)
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp h
      rw [← (mem_filter.mp hj).2]
      exact R.neighbor (.inl (t, i, j))

theorem support_degree (v : R.Hardware) :
    (R.support v).card + (if ∃ t i, v = R.root t i then 1 else 0) ≤ 3 := by
  rcases v with v | ⟨t, i, p⟩
  · have hn : ¬∃ t i, Sum.inl v = R.root t i := by simp [root]
    rw [if_neg hn, add_zero]
    exact card_image_le.trans ((Fintype.card_subtype _).ge.trans (R.degree v))
  · have ht : (univ.filter fun j => Tree.tip j = p).card ≤
        if 2 ^ Nat.clog 2 w ≤ p.val then 1 else 0 := by
      split_ifs with h
      · exact card_le_one.mpr fun a ha b hb =>
          Tree.tip_injective ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      · have h' (j : Fin w) : Tree.tip j ≠ p := by
          intro e
          rw [← e] at h
          exact h (Nat.le_add_right _ _)
        simp [h']
    have hr : (∃ b j, Sum.inr (t, i, p) = R.root b j) ↔ p = Tree.root w := by simp [root]
    have hc : (R.support (.inr (t, i, p))).card ≤
        (Tree.adj p).card + (univ.filter fun j => Tree.tip j = p).card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    simp only [hr]
    have := Tree.degree p
    omega

theorem size (hw : 0 < w) : Fintype.card R.Hardware ≤ Fintype.card R.V + 8 * Y * w := by
  simp only [Hardware, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  have h := Tree.size hw
  rw [Fintype.card_fin] at h
  have := Nat.mul_le_mul_left (2 * Y) h
  nlinarith

variable {A : Type} (p q : A → Fin Y) (lane : A → Fin n × Fin w)

private theorem path_mem (t : Bool) (e : PathEdge w A) :
    (R.pathEdge t p lane e).2 ∈ R.support (R.pathEdge t p lane e).1 := by
  obtain ⟨⟨k, hk⟩, a⟩ := e
  cases k with
  | zero =>
    simpa [pathEdge, walk, port, opposite] using R.neighbor (.inl (t, p a, (lane a).2))
  | succ k =>
    exact mem_union_left _ (mem_image.mpr ⟨_, Tree.climb_adj (lane a).2 (by omega), rfl⟩)

theorem supply_mem (e : R.Supply A n) :
    (R.supply p q lane e).2 ∈ R.support (R.supply p q lane e).1 := by
  rcases e with e | e | e
  · exact R.path_mem p lane false e
  · exact R.neighbor (.inr (.inl e.2))
  · exact R.path_mem q lane true e

theorem supply_card [Fintype A] :
    Fintype.card (R.Supply A n) =
      n * Fintype.card R.E + 2 * (Nat.clog 2 w + 1) * Fintype.card A := by
  simp [Supply, LayerEdge, PathEdge, Fintype.card_sigma]
  ring

end OAI.LinearAlgebra.MatrixExponent.Packing.Rotor
end

/-! # Realizing the good contacts by permutation networks and direct links -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Delivery
open Spectral
open scoped Classical

variable {P U X W F : Type} [Fintype P] [Field F]
  {leaf : P → X} {point : U → Bool → P} {good : U → Prop}
  {edge : U → W} {outLeaf : W → Bool → X} {cap : W → ℝ} {Y w : ℕ}
  {out : ∀ x, Port outLeaf cap Y x ↪ Fin Y} {l : P → ℝ} {u : ℝ}
  (d : Delivery leaf point good edge outLeaf cap Y w out l u) (R : Rotor F Y w)

def source (q : {i // good i}) (t : Bool) : X × R.Hardware :=
  (leaf (point q.val t), R.root false (d.terminal (point q.val t)))

def target (q : {i // good i}) (t : Bool) : X × R.Hardware :=
  ((d.plug q t).1, R.root true (d.plug q t).2)

def inputAt (x : X) (e : GoodEnd leaf point good x) := d.terminal (point e.val.1.val e.val.2)

def outputAt (x : X) (e : GoodEnd leaf point good x) :=
  out x (portOf leaf point good edge outLeaf cap Y d.agree d.slot e)

abbrev LocalWires (x : X) := R.Supply (GoodEnd leaf point good x) (d.layers x)
abbrev Wires := (Σ x, d.LocalWires R x) ⊕ {q // good q}

def inside (e : Σ x, d.LocalWires R x) : (X × R.Hardware) × (X × R.Hardware) :=
  let z := R.supply (d.inputAt e.1) (d.outputAt e.1) (d.lane e.1) e.2
  ((e.1, z.1), (e.1, z.2))

def supply : d.Wires R → (X × R.Hardware) × (X × R.Hardware) :=
  Sum.elim (d.inside R) (fun q => (d.target R q false, d.target R q true))

/-- All hardware and direct links for a group stay in that group. -/
theorem same_group {I : Type} (g : X → I)
    (h : ∀ q, good q → g (leaf (point q false)) = g (leaf (point q true)))
    (e : d.Wires R) : g (d.supply R e).1.1 = g (d.supply R e).2.1 := by
  cases e with
  | inl _ => rfl
  | inr q => exact h q.val q.property

variable [Fintype X] [Fintype U]

/-- The direct wire joins matching reserved outputs. Its internal bit
is summed exactly once, leaving equality on the two input terminals. -/
def deployRule :
    Packet.Rule F (fun q => (d.source R q false, d.source R q true))
      (fun _ : Unit => d.supply R) := by
  have each (x : X) :=
    R.deployRule (d.inputAt x) (d.outputAt x) (d.config x) (d.lane x) (d.input x) (d.routes x)
  let e : {q // good q} × Bool ≃ Σ x, GoodEnd leaf point good x :=
    (Equiv.sigmaFiberEquiv (fun q : {i // good i} × Bool => leaf (point q.1.val q.2))).symm
  have hp := ((Packet.Rule.parallel_one each).place (fun q => (q.1, q.2))).select e.toEmbedding
  have hq : Packet.Rule F (fun q : {i // good i} × Bool => (d.source R q.1 q.2, d.target R q.1 q.2))
      (fun _ : Unit => d.inside R) := hp
  exact hq.join_outputs

end OAI.LinearAlgebra.MatrixExponent.Packing.Delivery
end

/-! # Degree-three support shared by all good contacts -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

variable {Z F : Type} [Field F] {Y w : ℕ} (R : Rotor F Y w)

namespace Rotor

/-- Attach the predetermined cross-base links at output terminals. -/
def net (p : Z × Fin Y → Z × Fin Y) (v : Z × R.Hardware) : Finset (Z × R.Hardware) :=
  ((R.support v.2).image (Prod.mk v.1)) ∪
    ((univ.filter (fun i => v.2 = R.root true i)).image (fun i =>
      ((p (v.1, i)).1, R.root true (p (v.1, i)).2)))

theorem mem_net (p : Z × Fin Y → Z × Fin Y) (v u : Z × R.Hardware) :
    u ∈ R.net p v ↔ (u.1 = v.1 ∧ u.2 ∈ R.support v.2) ∨
      ∃ i, v.2 = R.root true i ∧ u = ((p (v.1, i)).1, R.root true (p (v.1, i)).2) := by
  obtain ⟨z, a⟩ := u
  simp only [net, mem_union, mem_image, mem_filter, mem_univ, true_and, Prod.mk.injEq]
  aesop

theorem net_symm (p : Z × Fin Y → Z × Fin Y) (hp : Function.Involutive p)
    {v u : Z × R.Hardware} (he : u ∈ R.net p v) : v ∈ R.net p u := by
  rw [mem_net] at he ⊢
  rcases he with ⟨hs, he⟩ | ⟨i, hi, rfl⟩
  · exact .inl ⟨hs.symm, R.support_symm he⟩
  · refine .inr ⟨(p (v.1, i)).2, rfl, ?_⟩
    simp only [Prod.mk.eta, hp (v.1, i)]
    exact Prod.ext rfl hi

/-- One connection at every input remains available for the exceptional
contacts, even if some outputs have no active good links. -/
theorem net_degree (p : Z × Fin Y → Z × Fin Y) (v : Z × R.Hardware) :
    (R.net p v).card + (if ∃ i, v.2 = R.root false i then 1 else 0) ≤ 3 := by
  have hd := R.support_degree v.2
  have he : (R.net p v).card ≤ (R.support v.2).card +
      (univ.filter fun i => v.2 = R.root true i).card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  by_cases h : ∃ t i, v.2 = R.root t i
  · rw [if_pos h] at hd
    obtain ⟨t, i, hi⟩ := h
    cases t <;> simp [hi, root, filter_eq] at he hd ⊢ <;> omega
  · have hn t i : v.2 ≠ R.root t i := fun h' => h ⟨t, i, h'⟩
    simp [hn] at he hd ⊢
    exact he.trans hd

end Rotor

variable {P U X W : Type} [Fintype P]
  {leaf : P → X} {point : U → Bool → P} {good : U → Prop}
  {edge : U → W} {outLeaf : W → Bool → X} {cap : W → ℝ}
  {out : ∀ x, Port outLeaf cap Y x ↪ Fin Y} {l : P → ℝ} {u : ℝ}
  (d : Delivery leaf point good edge outLeaf cap Y w out l u)

/-- Project the absolute group coordinates onto common hardware slots. -/
theorem Delivery.supply_mem (g : X → Z) (p : Z × Fin Y → Z × Fin Y)
    (links : ∀ q, p (Prod.map g id (d.plug q false)) = Prod.map g id (d.plug q true))
    (e : d.Wires R) :
    Prod.map g id (d.supply R e).2 ∈ R.net p (Prod.map g id (d.supply R e).1) := by
  rw [R.mem_net]
  rcases e with ⟨x, e⟩ | q
  · exact .inl ⟨rfl, R.supply_mem (d.inputAt x) (d.outputAt x) (d.lane x) e⟩
  · refine .inr ⟨(d.plug q false).2, rfl, ?_⟩
    exact congrArg (fun a : Z × Fin Y => (a.1, R.root true a.2)) (links q).symm

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# Attaching the contact trees to the rotor

Common core support consists of three parts. Each site has one rotor
and its gathering trees. Each output terminal has at most one direct
link, and each input terminal has one contact tree for exceptional traffic.
The full support adds tether connections at the input terminals.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Rotor
open Finset
open scoped Classical

variable {F X : Type} [Field F] {Y w L : ℕ} (R : Rotor F Y w)

abbrev Host (X : Type) (L : ℕ) := (X × R.Hardware) ⊕ ((X × Fin Y) × Tree.Node L)

def input (p : X × Fin Y) : R.Host X L := .inl (p.1, R.root false p.2)

theorem input_injective : Function.Injective (R.input (X := X) (L := L)) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ he
  simpa [input, root] using he

def hub : Detour.Hub (X × Fin Y) L → R.Host X L := Sum.elim R.input Sum.inr

theorem hub_injective : Function.Injective (R.hub (X := X) (L := L)) := by
  rintro (p|p) (q|q) he
  · exact congrArg Sum.inl (R.input_injective he)
  · cases he
  · cases he
  · exact congrArg Sum.inr (Sum.inr.inj he)

variable [Fintype X] (sw : Detour.Switch (X × Fin Y) L) (mate : X × Fin Y → X × Fin Y)

def links : R.Host X L → Finset (R.Host X L)
  | .inl v => (R.net mate v).image Sum.inl ∪
      ((univ.filter fun i => v.2 = R.root false i).image
        fun i => Sum.inr ((v.1, i), Tree.root L))
  | .inr v => (sw.adj (.inr v)).image R.hub

theorem links_net {v z : X × R.Hardware} (hz : z ∈ R.net mate v) :
    .inl z ∈ R.links sw mate (.inl v) := mem_union_left _ (mem_image_of_mem _ hz)

theorem links_detour {v z : Detour.Hub (X × Fin Y) L} (hz : z ∈ sw.adj v) :
    R.hub z ∈ R.links sw mate (R.hub v) := by
  cases v with
  | inl v =>
    have he := mem_singleton.mp hz
    subst z
    exact mem_union_right _ (mem_image.mpr ⟨v.2, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)
  | inr v => exact mem_image_of_mem _ hz

theorem links_symm (hm : Function.Involutive mate) (v z : R.Host X L)
    (hz : z ∈ R.links sw mate v) : v ∈ R.links sw mate z := by
  cases v with
  | inl v =>
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨q, hq, rfl⟩ := mem_image.mp hz
      exact R.links_net sw mate (R.net_symm mate hm hq)
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      have he : v = (v.1, R.root false i) := Prod.ext rfl (mem_filter.mp hi).2
      rw [he]
      exact R.links_detour sw mate (sw.adj_symm (.inl (v.1, i)) (.inr ((v.1, i), Tree.root L))
        (mem_singleton_self _))
  | inr v =>
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hz
    exact R.links_detour sw mate (sw.adj_symm _ _ hq)

theorem links_degree (v : R.Host X L) : (R.links sw mate v).card ≤ 3 := by
  cases v with
  | inl v =>
    have ha : (R.links sw mate (.inl v)).card ≤ (R.net mate v).card +
        (univ.filter fun i => v.2 = R.root false i).card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    have hb := R.net_degree mate v
    by_cases hi : ∃ i, v.2 = R.root false i
    · rw [if_pos hi] at hb
      obtain ⟨i, hi⟩ := hi
      simp [hi, root, filter_eq] at ha
      exact ha.trans hb
    · have hn i : v.2 ≠ R.root false i := fun he => hi ⟨i, he⟩
      simp [hn] at ha hb
      exact ha.trans hb
  | inr v => exact card_image_le.trans (sw.adj_degree _)

variable (N : X × Fin Y → Finset (X × Fin Y))

def full (v : R.Host X L) : Finset (R.Host X L) :=
  R.links sw mate v ∪ if hv : ∃ x, R.input x = v then (N hv.choose).image R.input else ∅

theorem links_sub (v : R.Host X L) : R.links sw mate v ⊆ R.full sw mate N v := subset_union_left

theorem input_full {x y} (hy : y ∈ N x) : R.input y ∈ R.full sw mate N (R.input x) := by
  have hv : ∃ z, R.input (L := L) z = R.input x := ⟨x, rfl⟩
  rw [full, dif_pos hv, R.input_injective hv.choose_spec]
  exact mem_union_right _ (mem_image_of_mem _ hy)

theorem full_symm (hm : Function.Involutive mate) (sym : ∀ x y, y ∈ N x → x ∈ N y)
    (v z : R.Host X L) (hz : z ∈ R.full sw mate N v) : v ∈ R.full sw mate N z := by
  rcases mem_union.mp hz with hh | hh
  · exact R.links_sub sw mate N z (R.links_symm sw mate hm _ _ hh)
  · split_ifs at hh with hv
    · obtain ⟨q, hq, rfl⟩ := mem_image.mp hh
      exact hv.choose_spec ▸ R.input_full sw mate N (sym _ _ hq)
    · simp at hh

theorem full_degree {D : ℕ} (bound : ∀ x, (N x).card ≤ D) (v : R.Host X L) :
    (R.full sw mate N v).card ≤ 3 + D := by
  apply (card_union_le _ _).trans (Nat.add_le_add (R.links_degree sw mate v) ?_)
  split_ifs
  · exact card_image_le.trans (bound _)
  · simp

end OAI.LinearAlgebra.MatrixExponent.Packing.Rotor
end

/-! # Wire cost of all permutation layers and their direct links -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Delivery
open Finset
open scoped Classical

variable {P U X W F : Type} [Fintype P] [Fintype U] [Field F]
  {leaf : P → X} {point : U → Bool → P} {good : U → Prop}
  {edge : U → W} {outLeaf : W → Bool → X} {cap : W → ℝ} {Y w : ℕ}
  {out : ∀ x, Port outLeaf cap Y x ↪ Fin Y} {l : P → ℝ} {u : ℝ}
  (d : Delivery leaf point good edge outLeaf cap Y w out l u) (R : Rotor F Y w)

theorem card_ends (x : X) : Fintype.card (GoodEnd leaf point good x) ≤ d.layers x * Y * w := by
  simpa [mul_assoc, mul_left_comm] using Fintype.card_le_of_injective _ (d.input x)

variable [Fintype X]

/-- Charge a direct link to its first endpoint. Unused sites incur no
cost. All units are measured relative to the base budget. -/
theorem width_le (c : ℝ) (hc : 0 ≤ c) (hu : 0 ≤ u) (hR : (Fintype.card R.E : ℝ) ≤ c * Y * w)
    (s : Finset X) (hs : ∀ q, good q → ∀ t, leaf (point q t) ∈ s) :
    (Fintype.card (d.Wires R) : ℝ) * u ≤
      10 * (c + 2 * (Nat.clog 2 w + 1) + 1) * s.card := by
  let A := GoodEnd leaf point good
  let cost (x : X) := Fintype.card (d.LocalWires R x) + Fintype.card (A x)
  have links : Fintype.card {q // good q} ≤ ∑ x, Fintype.card (A x) := by
    let e := Equiv.sigmaFiberEquiv (fun q : {i // good i} × Bool => leaf (point q.1.val q.2))
    rw [← Fintype.card_sigma, Fintype.card_congr e, Fintype.card_prod, Fintype.card_bool]
    omega
  have total : Fintype.card (d.Wires R) ≤ ∑ x ∈ s, cost x := by
    rw [sum_subset (subset_univ s)]
    · simp only [Wires, Fintype.card_sum, Fintype.card_sigma, cost, sum_add_distrib]
      exact Nat.add_le_add_left links _
    · intro x _ hx
      have hempty : IsEmpty (A x) := ⟨fun q => hx (q.property ▸ hs q.val.1.val q.val.1.property q.val.2)⟩
      have h0 : Fintype.card (A x) = 0 := Fintype.card_eq_zero
      simp [cost, LocalWires, R.supply_card, d.empty x hempty, A] at h0 ⊢
  have localCost (x : X) : (cost x : ℝ) * u ≤ 10 * (c + 2 * (Nat.clog 2 w + 1) + 1) := by
    have hA : (Fintype.card (A x) : ℝ) * u ≤ 10 := calc
      _ ≤ (d.layers x : ℝ) * Y * w * u := mul_le_mul_of_nonneg_right (by exact_mod_cast d.card_ends x) hu
      _ ≤ _ := d.cost x
    have hE : (d.layers x : ℝ) * Fintype.card R.E * u ≤ c * 10 := calc
      _ ≤ (d.layers x : ℝ) * (c * Y * w) * u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _)) hu
      _ = c * ((d.layers x : ℝ) * Y * w * u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (d.cost x) hc
    have := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 2 * (Nat.clog 2 w + 1))
    simp only [cost, LocalWires, R.supply_card, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith
  calc
    _ ≤ (∑ x ∈ s, (cost x : ℝ)) * u := mul_le_mul_of_nonneg_right (by exact_mod_cast total) hu
    _ ≤ _ := by
      rw [sum_mul]
      simpa only [sum_const, nsmul_eq_mul, mul_comm] using sum_le_sum (fun x (_ : x ∈ s) => localCost x)

end OAI.LinearAlgebra.MatrixExponent.Packing.Delivery
end


