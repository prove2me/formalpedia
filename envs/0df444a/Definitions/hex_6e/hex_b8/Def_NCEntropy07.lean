-- Prove2me | Definitions.hex_6e.hex_b8.Def_NCEntropy07
-- name    : NCEntropy07
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:27:09.368357+00:00
-- url     : https://prove2.me/theorems/6eb89b1b-bc05-5176-a127-150704bbe2aa
-- title:
--   Simultaneous cycling of the three switched masks
-- statement:
--   At fixed switched ports and fixed outside masks, add the same element of $\mathbb Z/3\mathbb Z$ to every variant index. Each shift permutes the possible variant strings. The three resulting entropy deficits can therefore be averaged under one law. Subgroup index bounds control the cost of replacing a randomly chosen mask by a specified one.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.OfferTests, Noncomputability.OfferCopies, Noncomputability.PairedSource, Noncomputability.ProductCoordinate.

import Definitions.hex_06.hex_70.Def_NCEntropy06
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas

/- Noncomputability.OfferTests -/
section
/-! # Validity of the comparison experiment at every admissible scale -/

namespace Noncomputability.Sampling.Pivot.OfferGraph
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {n Δ b k : ℕ} {D : Type} [Fintype D] (g : OfferGraph n Δ)
    (A : ArraySource D b n) (p : ℝ) (t : Fin n → ℝ)

private theorem rates {p : ℝ} (hp : p ∈ Set.Ioc (0:ℝ) (1/10)) :
    0 < rawRate p ∧ rawRate p ≤ p/5 ∧ p^3 ∈ Set.Icc (0:ℝ) (1/2) ∧
    p^5 ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨lo, hi⟩ := hp
  have h : p ≤ 1 := by linarith
  refine ⟨by unfold rawRate; positivity, ?_, ⟨by positivity, ?_⟩, by positivity, ?_⟩
  · norm_num [rawRate]
    linarith
  · rw [pow_succ]
    exact (mul_le_of_le_one_left lo.le (pow_le_one₀ lo.le h)).trans (by linarith)
  · exact pow_le_one₀ lo.le h

private theorem eligible_range {a t d : ℝ} (ha : 0 < a) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hd : d ∈ Set.Icc (0:ℝ) (1/2)) :
    a/2 ≤ eligibleRate a t d ∧ eligibleRate a t d ≤ a := by
  have low := mul_nonneg ht.1 hd.1
  have high := (mul_le_of_le_one_left hd.1 ht.2).trans hd.2
  unfold eligibleRate
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left high ha.le]
  · nlinarith [mul_nonneg ha.le low]

/-- At admissible scales the whole list fits into the surviving
raw mass on either side, including the diagonal check. -/
theorem feasible (hp : p ∈ Set.Ioc (0:ℝ) (1/10))
    (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2) (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) :
    Feasible (rawRate p) (p^3) t (g.rate (p^5)) ∧
    Feasible p (p^3) t (fun j i => g.rate (p^5) i j) := by
  obtain ⟨ha,hap,hd,hq⟩ := rates hp
  have drop : p^3 ∈ Set.Icc (0:ℝ) 1 := ⟨hd.1, by linarith [hd.2]⟩
  have x i := (eligible_range ha (ht i) hd).1
  have y j := (eligible_range hp.1 (ht j) hd).1
  refine ⟨⟨fun i => lt_of_lt_of_le (half_pos ha) (x i),
    fun i => (g.row_budget hq i).trans (adm.trans (x i)),
    fun i j => (g.rate_bounds hq i j).1, ht, drop⟩,
    ⟨fun j => lt_of_lt_of_le (half_pos hp.1) (y j),
    fun j => (g.column_budget hq j).trans (adm.trans (le_trans ?_ (y j))),
    fun j i => (g.rate_bounds hq i j).1, ht, drop⟩⟩
  linarith [hp.1]

private theorem port_bounds {θ u q κ : ℝ} {e : Fin n → ℝ} {P : Fin n → Fin n → ℝ}
    (hk : 0 ≤ κ) (hu : 0 ≤ u)
    (rate : ∀ i j, P i j ∈ Set.Icc (0:ℝ) q)
    (full : ∀ i, κ/2 ≤ θ + e i - ∑ j, P i j)
    (absent : ∀ i, κ ≤ 1 - θ - e i - u) :
    Bounds (fun i => portMass θ (e i) u (P i)) q κ := by
  refine ⟨?_, fun i j => (rate i j).2, full, absent⟩
  rintro i (w | j)
  · rcases w with _ | (_ | _)
    · exact hk.trans (absent i)
    · exact hu
    · exact (div_nonneg hk (by norm_num : (0:ℝ) ≤ 2)).trans (full i)
  · exact (rate i j).1

/-- A base law with the two hash marginals now gives a valid test.
No independence between the arrays is needed. -/
theorem valid (even : 2 ∣ b) (hp : p ∈ Set.Ioc (0:ℝ) (1/10))
    (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2) (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) :
    (g.test A p t).Valid (p^5) (p/2) := by
  obtain ⟨ha,hap,hd,hq⟩ := rates hp
  have x i := eligible_range ha (ht i) hd
  have y j := eligible_range hp.1 (ht j) hd
  have hκ := half_pos hp.1
  refine ⟨even,hκ,A.pos,A.one,A.hx,A.hy,?_,?_,fun i => port_total _ _ _ _,
    fun i => port_total _ _ _ _,g.support A p t,g.executed A p t⟩
  · apply port_bounds hκ.le ha.le (g.rate_bounds hq)
    · intro i
      linarith [hp.2,(x i).1,g.row_budget hq i]
    · intro i
      linarith [hp.2,(x i).2]
  · apply port_bounds hκ.le le_rfl (fun j i => g.rate_bounds hq i j)
    · intro j
      linarith [(y j).1,g.column_budget hq j,hp.1]
    · intro j
      linarith [(y j).2,hp.2]

theorem bias_range (hp : p ∈ Set.Ioc (0:ℝ) (1/10)) (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (i : Fin n) :
    let T := g.test A p t
    4/5 ≤ meanFraction T.p i ∧ (1 - meanFraction T.p i - meanFraction T.r i) ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨ha,hap,hd,_⟩ := rates hp
  have x := eligible_range ha (ht i) hd
  have y := eligible_range hp.1 (ht i) hd
  intro T
  unfold T meanFraction
  simp only [test, port_width]
  refine ⟨?_, ?_, ?_⟩ <;> linarith [hp.1, hp.2, x.1, x.2, y.1, y.2]

theorem typed_widths (τ : Fin n → Fin k) (i : Fin n) :
    let T := g.test A p (typeShare ∘ τ)
    meanFraction T.p i = Repair.firstWidth (4/5 + rawRate p + rawRate p/2) (rawRate p)
      (Repair.rate p (τ i)) ∧
    meanFraction T.r i = Repair.secondWidth p (Repair.rate p (τ i)) := by
  intro T
  unfold T meanFraction
  simp only [test, port_width, Function.comp_apply, typeShare, eligibleRate,
    Repair.firstWidth, Repair.secondWidth, Repair.rate]
  constructor <;> ring

theorem mark_range (τ : Fin n → Fin k) (i : Fin n) :
    (typeShare ∘ τ) i ∈ Set.Icc (0:ℝ) 1 := by
  change typeShare (τ i) ∈ _
  have pos := Nat.cast_pos (α := ℝ) |>.mpr (Nat.zero_lt_of_lt (τ i).isLt)
  unfold typeShare
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ pos, one_mul]
  exact_mod_cast Nat.succ_le_of_lt (τ i).isLt

theorem small (hp : p ∈ Set.Ioc (0:ℝ) (1/10)) (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2) :
    80 * (Δ:ℝ) * (p^5)^2 ≤ 7 := by
  obtain ⟨_, hap, _, hq⟩ := rates hp
  have h := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right hq.1 hq.2) (Nat.cast_nonneg (α := ℝ) Δ)
  rw [sq]
  linarith [hp.2]

end Noncomputability.Sampling.Pivot.OfferGraph
end

/- Noncomputability.OfferCopies -/
section
/-! # Replication of the comparison graph on numbered sites -/

namespace Noncomputability.Sampling.Pivot.OfferGraph
open Finset
open scoped Classical

theorem copies {m k n Δ : ℕ} (g : OfferGraph k Δ) (e : Repair.Port m (Fin k) ≃ Fin n) :
    ∃ h : OfferGraph n Δ, h.S = representatives e g.S ∧
      ∀ i j, (e i,e j) ∈ h.H ↔ i.1 = j.1 ∧ (i.2,j.2) ∈ g.H := by
  let H : Edges n := univ.filter fun x =>
    (e.symm x.1).1 = (e.symm x.2).1 ∧ ((e.symm x.1).2, (e.symm x.2).2) ∈ g.H
  let S := representatives e g.S
  have selected (i : Fin n) (hi : i ∈ S) : (e.symm i).2 ∈ g.S := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    rw [e.symm_apply_apply]
    exact (mem_product.mp hx).2
  have apart (i : Fin n) (hi : i ∈ S) (loop : (i,i) ∈ H) : False :=
    g.apart _ (selected i hi) (mem_filter.mp loop).2.2
  have atSite (i j : Fin n) (h : incident H S i j) :
      (e.symm i).1 = (e.symm j).1 ∧ incident g.H g.S (e.symm i).2 (e.symm j).2 := by
    rcases h with edge | ⟨rfl, hi⟩
    · exact ⟨(mem_filter.mp edge).2.1, Or.inl (mem_filter.mp edge).2.2⟩
    · exact ⟨rfl, Or.inr ⟨rfl, selected _ hi⟩⟩
  let embed (i : Fin n) (t : Fin k) := e ((e.symm i).1, t)
  have outdeg (i : Fin n) : (univ.filter fun j => incident H S i j).card ≤ Δ := by
    have sub : (univ.filter fun j => incident H S i j) ⊆
        (g.lists.first (e.symm i).2).image (embed i) := by
      intro j hj
      obtain ⟨same, edge⟩ := atSite i j (mem_filter.mp hj).2
      refine mem_image.mpr ⟨(e.symm j).2, mem_filter.mpr ⟨mem_univ _, edge⟩, ?_⟩
      unfold embed
      rw [same, Prod.mk.eta, e.apply_symm_apply]
    exact (card_le_card sub).trans (card_image_le.trans (g.lists.first_degree _))
  have indeg (j : Fin n) : (univ.filter fun i => incident H S i j).card ≤ Δ := by
    have sub : (univ.filter fun i => incident H S i j) ⊆
        (g.lists.second (e.symm j).2).image (embed j) := by
      intro i hi
      obtain ⟨same, edge⟩ := atSite i j (mem_filter.mp hi).2
      refine mem_image.mpr ⟨(e.symm i).2, mem_filter.mpr ⟨mem_univ _, edge⟩, ?_⟩
      unfold embed
      rw [← same, Prod.mk.eta, e.apply_symm_apply]
    exact (card_le_card sub).trans (card_image_le.trans (g.lists.second_degree _))
  refine ⟨⟨H, S, apart, outdeg, indeg⟩, rfl, ?_⟩
  intro i j
  simp [H]

end Noncomputability.Sampling.Pivot.OfferGraph
end

/- Noncomputability.PairedSource -/
section
/-! # The uniform source for a fixed Bell pairing -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- Sampling two coordinates uniformly makes the first independent of
every function of the second, including a relabelling of its ports. -/
private theorem uniform_independent {H X Z : Type} [Fintype H] [Fintype X]
    [Nonempty H] [Nonempty X] [DecidableEq H] [DecidableEq Z] (f : X → Z) (a : Z) (y : H) :
    let u := fun _ : H × X => (Fintype.card (H × X) : ℝ)⁻¹
    law u (fun z => (z.1, f z.2)) (y,a) =
      law u Prod.fst y * law u (fun z => f z.2) a := by
  intro u
  let r := (Fintype.card (H × X) : ℝ)⁻¹
  let s := ∑ x, if f x = a then r else 0
  have joint : law u (fun z => (z.1, f z.2)) (y,a) = s := by
    rw [law, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : f x = a <;> simp [h,u,r]
  have left : law u Prod.fst y = (Fintype.card X : ℝ) * r := by
    rw [law, Fintype.sum_prod_type, sum_comm]
    simp [u, r]
  have right : law u (fun z => f z.2) a = (Fintype.card H : ℝ) * s := by
    rw [law, Fintype.sum_prod_type]
    simp [u, s, r]
  have norm : (Fintype.card H : ℝ) * (Fintype.card X : ℝ) * r = 1 := by
    rw [← Nat.cast_mul, ← Fintype.card_prod]
    exact mul_inv_cancel₀ (by positivity)
  rw [joint, left, right, ← mul_assoc, mul_comm _ (Fintype.card H : ℝ),
    ← mul_assoc, norm, one_mul]

/-- The two arrays use the same uniform words along the pairing.
The hash tables are independent of either array. -/
theorem paired_source {b n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∃ A : ArraySource (Tables b n × Rows b n) b n,
      A.h = Prod.fst ∧ A.X = Prod.snd ∧ A.Y = (fun z => z.2 ∘ σ.symm) ∧
      A.base = fun _ => (Fintype.card (Tables b n × Rows b n) : ℝ)⁻¹ := by
  letI := Switching.hash_nonempty b
  refine ⟨{ base := fun _ => (Fintype.card (Tables b n × Rows b n) : ℝ)⁻¹
            h := Prod.fst
            X := Prod.snd
            Y := fun z => z.2 ∘ σ.symm
            pos := fun _ => by positivity
            one := ?_
            hx := fun a y => uniform_independent (fun x : Rows b n => x) a y
            hy := fun a y => uniform_independent (fun x : Rows b n => x ∘ σ.symm) a y },
    rfl, rfl, rfl, rfl⟩
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.ProductCoordinate -/
section
/-! # Marginals of a product with different coordinate laws -/

namespace Noncomputability.Sampling
open Finset

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (f : I → J → ℝ) (one : ∀ i, ∑ x, f i x = 1)
include one

theorem product_mass : (∑ s : I → J, ∏ j, f j (s j)) = 1 := by
  rw [← Fintype.prod_sum f]
  simp [one]

/-- A test of a single coordinate can be averaged using its own law. -/
theorem product_coordinate (i : I) (g : J → ℝ) :
    (∑ s : I → J, (∏ j, f j (s j)) * g (s i)) = ∑ x, f i x * g x := by
  let q (j : I) (x : J) := f j x * (if j = i then g x else 1)
  have term (s : I → J) : (∏ j, f j (s j)) * g (s i) = ∏ j, q j (s j) := by
    simp only [q, prod_mul_distrib]
    simp
  have row (j : I) : ∑ x, q j x = if j = i then ∑ x, f i x * g x else 1 := by
    by_cases h : j = i <;> simp [q, h, one]
  simp_rw [term, ← Fintype.prod_sum q, row]
  simp

end Noncomputability.Sampling
end

/- Noncomputability.NominationCancel -/
section
/-! # Cancelling a mutually nominated pair at fixed record -/

namespace Noncomputability.Sampling.Nomination
open Finset
open scoped Classical

variable {D : Type} {n Δ : ℕ} {G : Graph n Δ} {t : Noncomputability.Sampling.Nomination.Trial D n} {i j : Fin n}

/-- Both ports abstain. The first keeps its original full symbol.
The second either drops its symbol or keeps it, according to the stage. -/
def cancel (t : Noncomputability.Sampling.Nomination.Trial D n) (i j : Fin n) (b : Option Bool) : Noncomputability.Sampling.Nomination.Trial D n :=
  (t.1, Function.update t.2.1 i (.inl (some true)), Function.update t.2.2 j (.inl b))

def restore (t : Noncomputability.Sampling.Nomination.Trial D n) (i j : Fin n) : Noncomputability.Sampling.Nomination.Trial D n :=
  (t.1, Function.update t.2.1 i (.inr j), Function.update t.2.2 j (.inr i))

/-- Knowing the pair suffices to reconstruct the original trial. -/
theorem restore_cancel (h : executes G t i j) (b : Option Bool) :
    restore (cancel t i j b) i j = t := by
  simp [restore, cancel, ← h.2.2.1, ← h.2.2.2, Function.update_eq_self]

private theorem other_erased (h : executes G t i j) (b : Option Bool)
    (k : Fin n) (ne : k ≠ j) :
    k ∈ erasedY G (cancel t i j b) ↔ k ∈ erasedY G t := by
  simp only [erasedY, mem_filter, mem_univ, true_and]
  refine exists_congr fun l => ?_
  by_cases eq : l = i
  · subst l
    simp [executes, cancel, h.2.2.1, Ne.symm ne]
  · simp [executes, cancel, eq, ne]

private theorem first_unchanged (h : executes G t i j) (b : Option Bool) :
    (fun k => width ((cancel t i j b).2.1 k)) = fun k => width (t.2.1 k) := by
  funext k
  by_cases eq : k = i
  · subst k
    simp [cancel, h.2.2.1, width]
  · simp [cancel, eq]

/-- The second port had already lost its width to the execution.
Setting its new width to zero preserves the post-erasure record. -/
theorem cancel_X (h : executes G t i j) : recordX G (cancel t i j none) = recordX G t := by
  refine Prod.ext rfl (Prod.ext (first_unchanged h none) ?_)
  funext k
  dsimp only [recordX]
  by_cases eq : k = j
  · subst k
    have erased : j ∈ erasedY G t := mem_filter.mpr ⟨mem_univ _, i, h⟩
    simp [cancel, width, erased]
  · simp only [other_erased h none k eq]
    simp [cancel, eq]

/-- After the first observations are restored we can keep both widths. -/
theorem cancel_Y (h : executes G t i j) :
    recordY (cancel t i j (some true)) = recordY t := by
  refine Prod.ext rfl (Prod.ext (first_unchanged h (some true)) ?_)
  funext k
  dsimp only [recordY]
  by_cases eq : k = j
  · subst k
    simp [cancel, h.2.2.2, width]
  · simp [cancel, eq]

end Noncomputability.Sampling.Nomination
end

/- Noncomputability.NominationMass -/
section
/-! # Cost of cancelling two independent nominations -/

namespace Noncomputability.Sampling.Nomination
open Finset

variable {D : Type} {n Δ : ℕ} {G : Graph n Δ} {t : Noncomputability.Sampling.Nomination.Trial D n} {i j : Fin n}
    {q κ : ℝ} {p r : Fin n → Port n → ℝ}

/-- Only a single weight changes. Multiplication by the other weights
avoids dividing by a product that could vanish. -/
private theorem reset_weight (hp : Bounds p q κ) (hκ : 0 < κ)
    (s : Fin n → Port n) (src : s i = .inr j) (b : Option Bool) (c : ℝ)
    (low : κ ≤ c * p i (.inl b)) :
    (∏ k, p k (s k)) ≤ c*q/κ * ∏ k, p k (Function.update s i (.inl b) k) := by
  have hq : 0 ≤ q := (hp.nonneg i _).trans (hp.nominate i j)
  have cost : p i (s i) ≤ c*q/κ * p i (.inl b) := by
    rw [src, div_mul_eq_mul_div, le_div_iff₀ hκ]
    refine (mul_le_mul_of_nonneg_right (hp.nominate i j) hκ.le).trans ?_
    exact (mul_le_mul_of_nonneg_left low hq).trans_eq (by ring)
  have other :
      (∏ k ∈ univ.erase i, p k (Function.update s i (.inl b) k)) =
        ∏ k ∈ univ.erase i, p k (s k) := by
    exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1]
  rw [← mul_prod_erase univ (fun k => p k (s k)) (mem_univ i),
    ← mul_prod_erase univ (fun k => p k (Function.update s i (.inl b) k)) (mem_univ i),
    other, Function.update_self, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right cost (prod_nonneg fun k _ => hp.nonneg k _)

variable (base : D → ℝ) (hb : ∀ d, 0 ≤ base d) (hp : Bounds p q κ)
    (hr : Bounds r q κ) (hκ : 0 < κ)

include hb hp hr

theorem mass_nonneg (t : Noncomputability.Sampling.Nomination.Trial D n) : 0 ≤ mass base p r t :=
  mul_nonneg (hb _) (mul_nonneg (prod_nonneg fun i _ => hp.nonneg i _)
    (prod_nonneg fun j _ => hr.nonneg j _))

include hκ

private theorem cancel_weight (h : executes G t i j) (b : Option Bool) (c : ℝ)
    (low : κ ≤ c * r j (.inl b)) :
    mass base p r t ≤ 2*c*q^2/κ^2 * mass base p r (cancel t i j b) := by
  have left := reset_weight hp hκ t.2.1 h.2.2.1 (some true) 2
    (by linarith only [hp.full i])
  have right := reset_weight hr hκ t.2.2 h.2.2.2 b c low
  have both := mul_le_mul left right (prod_nonneg fun k _ => hr.nonneg k _)
    ((prod_nonneg fun k _ => hp.nonneg k _).trans left)
  refine (mul_le_mul_of_nonneg_left both (hb t.1)).trans_eq ?_
  dsimp only [mass, cancel]
  ring

theorem weight_X (h : executes G t i j) :
    mass base p r t ≤ 2*q^2/κ^2 * mass base p r (cancel t i j none) := by
  simpa only [mul_one] using cancel_weight base hb hp hr hκ h none 1
    (by simpa only [one_mul] using hr.absent j)

theorem weight_Y (h : executes G t i j) :
    mass base p r t ≤ 4*q^2/κ^2 * mass base p r (cancel t i j (some true)) := by
  simpa only [show (2:ℝ)*2 = 4 by norm_num] using
    cancel_weight base hb hp hr hκ h (some true) 2 (by linarith only [hr.full j])

end Noncomputability.Sampling.Nomination
end

/- Noncomputability.CoinProduct -/
section
/-! # Public product coins and refinements of the flags -/

namespace Noncomputability.Sampling.Pivot
open Control Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k n b Δ : ℕ} {D : Type}

/-- Only representatives have a nontrivial coin. Their biases are allowed
to vary across types. -/
theorem coin_product (m : ℕ) (V : Finset (Fin k)) (γ : Fin k → ℝ)
    (bias : ∀ j ∈ V, 0 ≤ γ j ∧ γ j ≤ 1) :
    (∀ c : Coins m k, 0 ≤ coinMass V γ c) ∧
    (∑ c : Coins m k, coinMass V γ c) = 1 ∧
    (∀ i : Repair.Port m (Fin k), i.2 ∈ V →
      (∑ c : Coins m k, if c i = true then coinMass V γ c else 0) = γ i.2) := by
  have row (i : Repair.Port m (Fin k)) : ∑ z, coinWeight V γ i z = 1 := by
    simp [coinWeight]
  have nn (i : Repair.Port m (Fin k)) (z : Bool) : 0 ≤ coinWeight V γ i z := by
    by_cases h : i.2 ∈ V
    · obtain ⟨lo, hi⟩ := bias i.2 h
      cases z <;> simp [coinWeight, h, lo, hi]
    · cases z <;> simp [coinWeight, h]
  refine ⟨fun c => prod_nonneg fun i _ => nn i (c i), product_mass _ row, ?_⟩
  intro i hi
  have eq := product_coordinate _ row i (fun z => if z = true then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at eq
  exact eq.trans (by simp [coinWeight, hi])

/-- Adding independent public coins implements the required conditional
success probabilities even on zero-weight trials. -/
theorem Test.product_coins [Fintype D] (T : Test D b n Δ) {q κ : ℝ}
    (valid : T.Valid q κ) (e : Repair.Port m (Fin k) ≃ Fin n)
    (V : Finset (Fin k)) (γ : Fin k → ℝ) (bias : ∀ j ∈ V, 0 ≤ γ j ∧ γ j ≤ 1) :
    T.CoinLaw e V γ (T.productCoins V γ) := by
  obtain ⟨nn, one, hit⟩ := coin_product m V γ bias
  refine ⟨fun t c => mul_nonneg (mass_nonneg T.base valid.pos valid.hp valid.hr t) (nn c),
    ?_, ?_⟩
  · intro t
    simp only [productCoins, ← mul_sum, one, mul_one]
  · intro t i hi _
    rw [← hit i (mem_product.mp hi).2, mul_sum]
    simp only [mul_ite, mul_zero, productCoins]

/-- Summing away the hidden input of the trial leaves just the
nomination flags and independent check coins. -/
theorem BellPlan.public_of_coin_refinement {p F : ℝ} (r : BellPlan m k Δ b p F)
    (product : r.P = r.T.productCoins r.V r.γ)
    {Ω : Type} [Fintype Ω] (a : Ω → ℝ) (w : Ω → Flags r.n) (c : Ω → Coins m k)
    (project : law a (fun i => (w i,c i)) =
      fun z => r.T.flagMass z.1 * coinMass r.V r.γ z.2) :
    r.Public a w c := by
  letI := r.fd
  intro f
  have push : (∑ i, a i * f (w i) (c i)) =
      ∑ z : Flags r.n × Coins m k, law a (fun i => (w i,c i)) z * f z.1 z.2 := by
    simp only [law, sum_mul]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp [ite_mul]
  rw [push, project, Fintype.sum_prod_type, product]
  conv_rhs => rw [Fintype.sum_prod_type]
  symm
  calc
    _ = ∑ d, r.T.base d * ∑ w, ∑ c, r.T.flagMass w * coinMass r.V r.γ c * f w c := by
      refine sum_congr rfl fun d _ => ?_
      simp only [mul_sum, Test.productCoins, Test.w, Nomination.mass, Test.flagMass, mul_assoc]
    _ = _ := by rw [← sum_mul, r.valid.one, one_mul]

/-- One may first sample any refinement of the flag distribution and
then adjoin the independent coins. -/
theorem BellPlan.public_of_coin_product {p F : ℝ} (r : BellPlan m k Δ b p F)
    (product : r.P = r.T.productCoins r.V r.γ)
    {Ω : Type} [Fintype Ω] (a : Ω → ℝ) (w : Ω → Flags r.n)
    (project : law a w = r.T.flagMass) :
    r.Public (fun z : Ω × Coins m k => a z.1 * coinMass r.V r.γ z.2)
      (fun z => w z.1) Prod.snd := by
  apply r.public_of_coin_refinement product
  funext ⟨v,c⟩
  change law (fun z : Ω × Coins m k => a z.1 * coinMass r.V r.γ z.2)
    (fun z => (w z.1,z.2)) (v,c) = r.T.flagMass v * coinMass r.V r.γ c
  rw [← project, law, law, Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : w i = v <;> simp [h]

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.GeneratedPlan -/
section
/-! # One reference value and a Bell plan at every positive blocklength -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- Compute F on one site, before the number of sites or the action
is chosen. Copy the same graph and the same type parameters at each site. -/
theorem plans_from_graph {k Δ b : ℕ} (g : OfferGraph k Δ)
    (R : PermutationTest.Relations (Fin k)) (cycles : R.ShortCycles)
    (types : ∀ i j, (i,j) ∈ g.H ↔ R.Arrow i j) (even : 2 ∣ b)
    {p : ℝ} (hp : p ∈ Set.Ioc (0:ℝ) (1/10)) (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2) :
    ∃ F : ℝ, ∀ (m : ℕ) (σ : Fin k → PermutationTest.Perm m),
      R.D₂ σ = 0 → R.D₃ σ = 0 →
      ∃ (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ),
        r.R = R ∧ r.H = g.H ∧ r.V = g.S ∧ r.σ = σ ∧ r.Uses h := by
  obtain ⟨B, _, _, _, _⟩ := paired_source (b := b) (1 : Equiv.Perm (Fin k))
  let U := g.test B p typeShare
  let γ i := 1 - meanFraction U.p i - meanFraction U.r i
  have share (i : Fin k) : typeShare i ∈ Set.Icc (0:ℝ) 1 := OfferGraph.mark_range id i
  have bias (i : Fin k) : γ i ∈ Set.Icc (0:ℝ) 1 := (g.bias_range B p typeShare hp share i).2
  refine ⟨U.meanLoss 1, ?_⟩
  intro m σ pair triple
  let n := Fintype.card (Repair.Port m (Fin k))
  let e : Repair.Port m (Fin k) ≃ Fin n := Fintype.equivFin _
  let τ : Fin n → Fin k := fun i => (e.symm i).2
  let t := typeShare ∘ τ
  let π := (e.symm.trans (Repair.typed σ)).trans e
  obtain ⟨h, checked, edges⟩ := g.copies e
  obtain ⟨A, ah, ax, ay, base⟩ := paired_source (b := b) π
  let T := h.test A p t
  have valid : T.Valid (p^5) (p/2) :=
    h.valid A p t even hp adm (OfferGraph.mark_range τ)
  have same (i : Repair.Port m (Fin k)) :
      meanFraction T.p (e i) = meanFraction U.p i.2 ∧
      meanFraction T.r (e i) = meanFraction U.r i.2 := by
    have x := h.typed_widths A p τ (e i)
    have y := g.typed_widths B p id i.2
    have eq : τ (e i) = i.2 := by simp [τ]
    rw [eq] at x
    exact ⟨x.1.trans y.1.symm, x.2.trans y.2.symm⟩
  have outdeg (i) : (univ.filter fun j => (i,j) ∈ g.H).card ≤ Δ := by
    refine le_trans (card_le_card ?_) (g.outdeg i)
    intro j hj
    exact mem_filter.mpr ⟨mem_univ j, Or.inl (mem_filter.mp hj).2⟩
  have indeg (j) : (univ.filter fun i => (i,j) ∈ g.H).card ≤ Δ := by
    refine le_trans (card_le_card ?_) (g.indeg j)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ i, Or.inl (mem_filter.mp hi).2⟩
  let r : BellPlan m k Δ b p (U.meanLoss 1) :=
    { n := n, e := e, D := Tables b n × Rows b n, D₀ := Tables b k × Rows b k
      T := T, U := U, valid := valid
      single := g.valid B p typeShare even hp adm share
      identity := rfl
      R := R, cycles := cycles, H := g.H, types := types
      outdeg := outdeg, indeg := indeg, G := h.H, copies := edges
      ordinary := h.exact_arrows A p t
      reference := g.exact_arrows B p typeShare
      binary := h.binary_second A p t
      left := fun i => (same i).1
      right := fun i => (same i).2
      first := fun i => (g.bias_range B p typeShare hp share i).1
      initial := fun i => (g.typed_widths B p id i).1
      other := fun i => (g.typed_widths B p id i).2
      σ := σ, pair := pair, triple := triple, V := g.S
      checked := by rw [← checked]; exact h.exact_checks A p t
      γ := γ, rate := fun _ _ => rfl
      P := T.productCoins g.S γ
      coins := T.product_coins valid e g.S γ (fun i _ => bias i) }
  exact ⟨r,h,rfl,rfl,rfl,rfl,rfl,checked,⟨A,Equiv.refl _,rfl,ah,ax,ay,base⟩,
    rfl,fun i _ => bias i⟩

/-- The full type alphabet bounds both degrees, including checks,
since the relation graph has no loops. -/
theorem plans_from_relations {k b : ℕ}
    (R : PermutationTest.Relations (Fin k)) (cycles : R.ShortCycles) (V : Masks k)
    (even : 2 ∣ b) {p : ℝ} (hp : p ∈ Set.Ioc (0:ℝ) (1/10))
    (adm : (k:ℝ) * p^5 ≤ rawRate p / 2) :
    ∃ F : ℝ, ∀ (m : ℕ) (σ : Fin k → PermutationTest.Perm m),
      R.D₂ σ = 0 → R.D₃ σ = 0 →
      ∃ (r : BellPlan m k k b p F) (h : OfferGraph r.n k),
        r.R = R ∧ r.V = V ∧ r.σ = σ ∧ r.Uses h := by
  let H : Edges k := univ.filter fun z => R.Arrow z.1 z.2
  have types : ∀ i j, (i,j) ∈ H ↔ R.Arrow i j := by simp [H]
  let g : OfferGraph k k :=
    { H := H, S := V
      apart := fun i _ h => cycles.loopless i ((types i i).mp h)
      outdeg := fun _ => (card_le_univ _).trans (Fintype.card_fin _).le
      indeg := fun _ => (card_le_univ _).trans (Fintype.card_fin _).le }
  obtain ⟨F, plan⟩ := plans_from_graph g R cycles types even hp adm
  refine ⟨F, fun m σ pair triple => ?_⟩
  obtain ⟨r,h,rel,_,rep,action,used⟩ := plan m σ pair triple
  exact ⟨r,h,rel,rep,action,used⟩

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.BernoulliSwitch -/
section
/-! # Independent Bernoulli switches and uniform three-way choices -/

noncomputable section
namespace Noncomputability.Switching
open Finset

private def selected (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun u := univ.filter fun j => u j
  invFun S j := decide (j ∈ S)
  left_inv u := by funext j; simp
  right_inv S := by ext j; simp

private theorem mem_selected {n : ℕ} (u : Fin n → Bool) (j : Fin n) :
    j ∈ selected n u ↔ u j = true := by simp [selected]

variable (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)

include hp hp1 in
/-- Independent switches give a law with the prescribed one-port marginal,
including at the endpoints of the probability interval. -/
theorem independent_law :
    ∃ w : Law n p, ∀ S, w.mass S = ∏ j, if j ∈ S then p else 1-p := by
  let mass (S : Finset (Fin n)) := ∏ j, if j ∈ S then p else 1-p
  refine ⟨⟨mass, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · exact fun S => prod_nonneg fun _ _ => ite_nonneg hp (sub_nonneg.mpr hp1)
  · rw [← (selected n).sum_comp mass]
    simp only [mass, mem_selected]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b then p else 1-p)]
    simp [show p + (1-p) = 1 by ring]
  · intro i
    let w (j : Fin n) (b : Bool) := if b then p else if i = j then 0 else 1-p
    have term (u : Fin n → Bool) :
        (if i ∈ selected n u then mass (selected n u) else 0) = ∏ j, w j (u j) := by
      simp only [mem_selected]
      by_cases hi : u i = true
      · rw [if_pos hi]
        refine prod_congr rfl fun j _ => ?_
        by_cases h : i = j
        · subst j; simp [mem_selected, hi, w]
        · simp [mem_selected, w, h]
      · rw [if_neg hi]
        exact (prod_eq_zero (mem_univ i) (by simp [w, hi])).symm
    have total (j) : ∑ b, w j b = if i = j then p else 1 := by
      by_cases h : i = j <;> simp [w, h, show p + (1-p) = 1 by ring]
    rw [← (selected n).sum_comp (fun S => if i ∈ S then mass S else 0)]
    simp_rw [term, ← Fintype.prod_sum w, total]
    simp

include hp hp1 in
/-- Sampling the set of switched ports and the string of three-way choices
separately gives exactly the product law on pairs of local choices. -/
theorem independent_three :
    ∃ w : Law n p, (∀ S, w.mass S = ∏ j, if j ∈ S then p else 1-p) ∧
      ∀ F : Finset (Fin n) → (Fin n → Fin 3) → ℝ,
        (∑ t : Fin n → Fin 3, (∑ S, w.mass S * F S t)) / 3^n =
          ∑ u : Fin n → Bool × Fin 3, (∏ j, (if (u j).1 then p else (1-p))/3) *
            F (univ.filter fun j => (u j).1) (fun j => (u j).2) := by
  obtain ⟨w, hw⟩ := independent_law n p hp hp1
  refine ⟨w, hw, fun F => ?_⟩
  let e : (Fin n → Bool × Fin 3) ≃ (Fin n → Bool) × (Fin n → Fin 3) :=
    Equiv.arrowProdEquivProdArrow _ _ _
  rw [sum_comm, ← (selected n).sum_comp (fun S => ∑ t, w.mass S * F S t),
    ← e.symm.sum_comp, Fintype.sum_prod_type, sum_div]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_div, hw]
  refine sum_congr rfl fun t _ => ?_
  simp only [mem_selected, prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
    div_mul_eq_mul_div]
  rfl

end Noncomputability.Switching
end
end

/- Noncomputability.SwitchAssemblyModel -/
section
/-! # Combining the switch coin, ternary choice and ordinary flag -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {b n : ℕ} {p : ℝ}

def assembleSwitch (z : Masks n × Extra b n) : Fin n → Mask.SwitchFlag (Graph.widths b) :=
  fun i => ((decide (i ∈ z.1),(z.2 i).1),(z.2 i).2)

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.ActiveFlagsModel -/
section
/-! # The branch that remains after summing the unused flags -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open Graph Layout ReferencePurity RealPauli
open scoped Matrix Kronecker

variable {b n m k : ℕ} {C : Ports b}

variable {Δ : ℕ} {p F : ℝ}


abbrev RawFlags (b n : ℕ) := BellDraw b n × Extra b n

def representative (m k : ℕ) (x : RawFlags b n) : Initial m k b n :=
  (((x.1, (fun _ => (false,none), fun _ => (false,none)), x.1.1.2.2.2),
    fun _ => false), x.2)

def activeFlags (t : Assignment b n) (S : Masks n)
    (u : Fin n → Mask.SwitchFlag (widths b)) : RawFlags b n :=
  ((t,S,univ.filter fun i => (u i).1.1), fun i => ((u i).1.2,(u i).2))

def branchEntropy {J : Gates C} {valid : C.Valid p}
    {r : BellPlan m k Δ b p F} {h : OfferGraph r.n Δ}
    {up : Switching.Law r.n (3/5)} {act sw : Switching.Law r.n p}
    (P : Provisional J valid r h up act sw)
    (ρ : QIT.State (PortWord b r.n × PortWord b r.n))
    (t : Assignment b r.n) (S : Masks r.n) (u : Fin r.n → Mask.SwitchFlag (widths b)) :=
  ((P.branch (representative m k (activeFlags t S u))).applyState ρ).vonNeumann

end Noncomputability.Sampling.Pivot.ReportDraw
end
end

/- Noncomputability.ActivationCostModel -/
section
/-! # The two entropy terms at a fixed assignment and activation -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open Graph Layout ReferencePurity RealPauli
open scoped Matrix Kronecker

variable {b n m k : ℕ} {C : Ports b}

variable {Δ : ℕ} {p F : ℝ}

def maskEntropy (C : Ports b) (p : ℝ)
    (A : Mask.Dual (Mask.portWidths (widths b) n) → unitary (Register (Graph.total b*n) 1))
    (ρ : QIT.State (PortWord b n × PortWord b n)) (t : Assignment b n) :=
  let d := Mask.portWidths (widths b) n
  let U := t.1 ∪ (t.2.1 ×ˢ univ)
  ∑ u : Fin n → Mask.SwitchFlag (widths b), (∏ j, Mask.switchWeight (widths b) p (u j)) *
    (twirlState A (Mask.forget d U) (Mask.afterSecond d A ρ
      (Mask.flagEquiv (widths b) n (Mask.choice (widths b) C.R ∘ u)))).vonNeumann

def discardedBits (t : Assignment b n) (S : Masks n) : ℝ :=
  ((univ.filter fun i => (draw t S i).1 ≠ none).card : ℝ) * Graph.total b

end Noncomputability.Sampling.Pivot.ReportDraw
end
end

/- Noncomputability.SparsePayloadModel -/
section
/-! # Extending the selected payload words by zero on the complementary ports -/

namespace Noncomputability.Control
open Survival

def extendRows {b n k m : ℕ} (s : (Fin k ⊕ Fin m) ≃ Fin n) (v : Rows b k) : Rows b n :=
  fun j => Sum.elim v (fun _ => 0) (s.symm j)

end Noncomputability.Control
end

/- Noncomputability.AssignmentReadoutModel -/
section
/-! # A readout chosen before activation -/

noncomputable section
namespace Noncomputability.Sampling
open Control Switching Graph RealPauli ReferencePurity Finset Sharing
open scoped Matrix Classical
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096

variable {b n : ℕ}

/-- Two payloads give the same report precisely when their active raw
words and active hashes coincide. -/
def ReportFibres (t : Assignment b n) (S : Finset (Fin n)) {K : Type}
    (h : Survival.Rows b n → K) : Prop :=
  ∀ x y, h x = h y ↔ ∀ i ∈ S,
    (i ∈ assigned true t → x i = y i) ∧
    (i ∈ assigned false t → (t.2.2.2 i).map (x i) = (t.2.2.2 i).map (y i))

/-- The selected state is common to all reports, including reports in
different alphabets. Its moments retain both output indices. Tracing
them gives the corresponding coefficients of the reference. -/
def AssignmentReadout (L : Fin 5 → RandomPair.Change (V b))
    (w : Fin 56 → RandomPair.Change (V b)) (t : Assignment b n)
    (A : Mask.Dual (Mask.portWidths (widths b) n) → unitary (Register (total b*n) 1))
    {Q : Type} [Fintype Q] [DecidableEq Q] (Z : QIT.State (Q × PortWord b n))
    (side : QIT.State ((Fin n → Word b) × PortWord b n × Q)) : Prop :=
  let T := assigned true t ∪ assigned false t
  let U := t.1 ∪ (t.2.1 ×ˢ (univ : Finset Site))
  let V := T ×ˢ (univ : Finset Site)
  let H := fun S => Mask.forget (Mask.portWidths (widths b) n) S
  let N := fun S => twirlState A (H S) Z
  let g := fun I : Type => (Equiv.prodCongr (Equiv.refl I) (Equiv.prodComm (PortWord b n) Q)).trans
    (Equiv.prodAssoc _ _ _).symm
  ∃ (s : (Fin T.card ⊕ Fin (n-T.card)) ≃ Fin n)
    (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
    (ξ : QIT.State ((Survival.Rows b T.card × J) × PortWord b n × Q)),
    (∀ i, s (.inl i) ∈ T) ∧ (∀ i, s (.inr i) ∉ T) ∧
    (ξ.reindex (g _)).condMutualInfo = (N U).vonNeumann + (N V).vonNeumann -
      (N (U ∪ V)).vonNeumann - (N ∅).vonNeumann ∧
    (ξ.reindex (g _)).marginalBC = N U ∧
    (∀ (v : Survival.Rows b T.card) (x y : Q),
      (∑ i, sign (Survival.parity (v,i.1)) •
        (Matrix.of fun a c : PortWord b n => ξ.matrix (i,a,x) (i,c,y))) =
      noiseMap A (H U) (block Z.matrix x y * W (payloadMap L w n (extendRows s v,0)))) ∧
    (∀ v : Survival.Rows b T.card,
      (∑ i, sign (Survival.parity (v,i.1)) • block (ξ.reindex (g _)).marginalA.matrix i i) =
        coeff Z.matrix (W (payloadMap L w n (extendRows s v,0)))) ∧
    ∀ (S : Finset (Fin n)) (K : Type) [Fintype K] [DecidableEq K]
      (h : Survival.Rows b n → K), ReportFibres t S h →
      ∃ (f : Survival.Rows b T.card × J → K) (Φ : QIT.Channel (Survival.Rows b T.card × J) K),
        let σ := (Φ.prod (QIT.Channel.idChannel (PortWord b n × Q))).applyState ξ
        (∀ i x, i.1 = (fun j => x (s (.inl j))) → f i = h x) ∧
        (∀ z r, block σ.matrix z r = if z = r then
          ∑ i, if f i = z then block ξ.matrix i i else 0 else 0) ∧
        σ.conditionalEntropy =
          (readoutState side S).vonNeumann - (readoutState side ∅).vonNeumann ∧
        σ.marginalB.vonNeumann = (N U).vonNeumann

end Noncomputability.Sampling
end
end

/- Noncomputability.LocalReadoutModel -/
section
/-! # Entropy identities needed to apply local processing to the first readout -/
namespace Noncomputability.Layout.Readouts
open Graph Switching Finset
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

/-- At fixed first choices, U is the provisionally retained mask and V
consists of whole empty ports. The input state has registers for the
contents of those ports, the remaining first output and the second output.
The channel acts only on the first register.

These identities are obligations for a physical implementation. In
particular, the conditional mutual information has to agree with the
four values of the same switched entropy profile. -/
def LocalReadout {b n : ℕ} {T D B ι : Type} [Fintype T] [Fintype D] [DecidableEq D]
    [Fintype B] [DecidableEq B] [Fintype ι] (R : Readouts b n T D B ι) (C : Ports b)
    (f : Finset (Fin n × Site) → ℝ) : Prop :=
  ∀ t S, ∃ (U V : Finset (Fin n × Site)), Disjoint U V ∧
    ∃ (A P Q W : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype P) (_ : DecidableEq P)
      (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype W) (_ : DecidableEq W)
      (ω : QIT.State (A × (P × Q))) (Φ : QIT.Channel A W),
      let g := fun X : Type => (Equiv.prodCongr (Equiv.refl X) (Equiv.prodComm P Q)).trans
        (Equiv.prodAssoc X Q P).symm
      let σ := (Φ.prod (QIT.Channel.idChannel (P × Q))).applyState ω
      (ω.reindex (g A)).condMutualInfo = f U + f V - f (U ∪ V) - f ∅ ∧
      σ.marginalA.vonNeumann = R.labelEntropy t S ∧
      σ.conditionalEntropy = R.bits t S - R.loss t S ∧
      σ.marginalA.vonNeumann - (σ.reindex (g W)).marginalA.conditionalEntropy = R.info C t S

end Noncomputability.Layout.Readouts
end

/- Noncomputability.TripleCycle -/
section
/-! # Cycling all switch variants simultaneously

Use the same outside masks for all three strings. At each switched
port the three labels run through the full list of variants.
-/

namespace Noncomputability.Switching
open Finset

variable {n : ℕ} {L : Type} [Lattice L]

private theorem cycle_join (R : Fin 3 → L) (i : Fin 3) :
    R i ⊔ R (i+1) ⊔ R (i+2) = R 0 ⊔ R 1 ⊔ R 2 := by
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl
  · rfl
  · change R 1 ⊔ R 2 ⊔ R 0 = _
    rw [sup_comm _ (R 0), sup_assoc]
  · change R 2 ⊔ R 0 ⊔ R 1 = _
    rw [sup_assoc, sup_comm (R 2)]

/-- Adding a fixed shift to every digit permutes all length-n strings. -/
theorem cycle_sum (f : (Fin n → Fin 3) → ℝ) (k : Fin 3) :
    (∑ t, f (t + fun _ => k)) = ∑ t, f t :=
  Equiv.sum_comp (Equiv.addRight (fun _ : Fin n => k)) f

variable [OrderBot L] (F : (Fin n → L) → ℝ) (mono : Monotone F)
    (sub : ∀ H K, F (H ⊓ K) + F (H ⊔ K) ≤ F H + F K)
    (g : Fin n → L) (R : Fin 3 → L) (S : Finset (Fin n))

include mono sub

/-- Two applications of submodularity. Both meet terms dominate the
same configuration with noise removed on the switched ports. -/
theorem triple_point (t : Fin n → Fin 3) :
    F (patch g (fun _ => R 0 ⊔ R 1 ⊔ R 2) S) + 2 * F (patch g ⊥ S) ≤
      F (patch g (R ∘ t) S) + F (patch g (R ∘ (t + fun _ => 1)) S) +
        F (patch g (R ∘ (t + fun _ => 2)) S) := by
  let P (v : Fin n → Fin 3) := patch g (R ∘ v) S
  let u := t + fun _ => 1
  let v := t + fun _ => 2
  have low (a : Fin n → Fin 3) : patch g ⊥ S ≤ P a := by
    intro i
    by_cases hi : i ∈ S <;> simp [P,patch,hi]
  have high : P t ⊔ P u ⊔ P v = patch g (fun _ => R 0 ⊔ R 1 ⊔ R 2) S := by
    funext i
    by_cases hi : i ∈ S
    · simp only [P, patch, hi, if_true, Pi.sup_apply, Function.comp_apply, u, v, Pi.add_apply]
      exact cycle_join R (t i)
    · simp [P,patch,hi]
  have first := mono (le_inf (low t) (low u))
  have second := mono (le_inf (le_sup_of_le_left (low t) : patch g ⊥ S ≤ P t ⊔ P u) (low v))
  rw [← high]
  change _ ≤ F (P t) + F (P u) + F (P v)
  linarith only [first, second, sub (P t) (P u), sub (P t ⊔ P u) (P v)]

theorem triple_cycle :
    F (patch g (fun _ => R 0 ⊔ R 1 ⊔ R 2) S) + 2 * F (patch g ⊥ S) ≤
      3 * ((∑ t : Fin n → Fin 3, F (patch g (R ∘ t) S)) / 3^n) := by
  let f (t : Fin n → Fin 3) := F (patch g (R ∘ t) S)
  have total := sum_le_sum (s := univ) fun t => fun _ => triple_point F mono sub g R S t
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, sum_add_distrib, sum_add_distrib,
    cycle_sum f 1, cycle_sum f 2] at total
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith only [total]

end Noncomputability.Switching
end

/- Noncomputability.SwitchAverage -/
section
/-! # The physical switch law realizes the switched excess -/

namespace Noncomputability.Mask
open Finset Switching RealPauli

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) (n : ℕ)

/-- Split the local public flags into the ordinary array and the array of
switches and replacement types. The observable can depend on all ports. -/
private theorem product_mean (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (R : Fin 3 → Flag d) (F : Flag (portWidths d n) → ℝ) :
    ∃ w : Law n p, (∀ S, w.mass S = ∏ j, if j ∈ S then p else 1-p) ∧
      (∑ u : Fin n → SwitchFlag d, (∏ j, switchWeight d p (u j)) *
        F (flagEquiv d n (choice d R ∘ u))) =
      (∑ t : Fin n → Fin 3, ∑ g, weight (portWidths d n) g * ∑ S, w.mass S *
        F (flagEquiv d n (patch ((flagEquiv d n).symm g) (R ∘ t) S))) / 3^n := by
  obtain ⟨w, hw, avg⟩ := independent_three n p hp hp1
  refine ⟨w, hw, ?_⟩
  let e : (Fin n → SwitchFlag d) ≃ (Fin n → Bool × Fin 3) × (Fin n → Flag d) :=
    Equiv.arrowProdEquivProdArrow _ _ _
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  conv_rhs =>
    rw [sum_comm, ← (flagEquiv d n).sum_comp, sum_div]
  refine sum_congr rfl fun g _ => ?_
  rw [port_weight, Equiv.symm_apply_apply, ← mul_sum, mul_div_assoc,
    avg (fun S t => F (flagEquiv d n (patch g (R ∘ t) S))), mul_sum]
  refine sum_congr rfl fun u _ => ?_
  have same : choice d R ∘ e.symm (u,g) =
      patch g (R ∘ fun j => (u j).2) (univ.filter fun j => (u j).1) := by
    funext j
    simp [choice, e, patch, Equiv.arrowProdEquivProdArrow]
  rw [same, ← mul_assoc, mul_comm (∏ j, weight d (g j)), ← prod_mul_distrib]
  rfl

private theorem avg_sub (f : (Fin n → Fin 3) → ℝ) (c : ℝ) :
    (∑ t, (f t - c)) / 3^n = (∑ t, f t) / 3^n - c := by
  rw [sum_sub_distrib, sub_div, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    mul_div_cancel_left₀ _ (by positivity)]

/-- The equality holds for a joint input state, with no product assumption. -/
theorem product_excess {b m : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (R : Fin 3 → Flag d) (A : Dual (portWidths d n) → unitary (Register b m))
    (ρ : QIT.State (PairRows b m)) :
    ∃ w : Law n p, (∀ S, w.mass S = ∏ j, if j ∈ S then p else 1-p) ∧
      productExcess d n p R A ρ =
        (∑ t : Fin n → Fin 3, switchedExcess d n w A ρ (R ∘ t)) / 3^n := by
  obtain ⟨w, hw, h⟩ := product_mean d n p hp hp1 R
    (fun g => responseMean (portWidths d n) A A ρ (erase (portWidths d n) g))
  refine ⟨w, hw, ?_⟩
  simp only [productExcess, switchedExcess]
  rw [avg_sub, h]

end Noncomputability.Mask

namespace Noncomputability.Mask
open Switching

/-- Averaging any observable of the resulting flags under the independent
port law equals the average over switch sets and three-way choices. -/
theorem product_switch_average {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (d : Ω → ℕ) (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (R : Fin 3 → Flag d) (F : Flag (portWidths d n) → ℝ) :
    ∃ w : Law n p, (∀ S, w.mass S = ∏ j, if j ∈ S then p else 1-p) ∧
      (∑ u : Fin n → SwitchFlag d, (∏ j, switchWeight d p (u j)) *
        F (flagEquiv d n (choice d R ∘ u))) =
      (∑ t : Fin n → Fin 3, ∑ g, weight (portWidths d n) g * ∑ S, w.mass S *
        F (flagEquiv d n (patch ((flagEquiv d n).symm g) (R ∘ t) S))) / 3^n :=
  product_mean d n p hp hp1 R F

end Noncomputability.Mask
end

/- Noncomputability.PortCharacters -/
section
/-! # Displacement characters of an array

Restriction to individual ports inverts the sum of characters. Testing
one port at a time identifies the annihilator of each product of label
sets, including masks with a different retained set or flag on each port.
-/

noncomputable section
namespace Noncomputability.Mask
open Finset

variable {Ω : Type} (d : Ω → ℕ) (n : ℕ)

/-- Put a label on one port and set the other ports to zero. -/
private def liftPort (j : Fin n) : Label d →+ Label (portWidths d n) where
  toFun x t := if t.1 = j then x t.2 else 0
  map_zero' := by funext t; by_cases h : t.1 = j <;> simp [h] <;> rfl
  map_add' x y := by
    funext t
    by_cases h : t.1 = j <;> simp [h]
    rfl

private theorem lift_slice (j k : Fin n) (x : Label d) :
    (fun i => liftPort d n j x (k,i)) = if k = j then x else 0 := by
  funext i
  by_cases h : k = j <;> simp [liftPort, h] <;> rfl

private theorem portSum_lift (f : Fin n → Dual d) (j : Fin n) (x : Label d) :
    portSum d n f (liftPort d n j x) = f j x := by
  change (∑ k, f k (fun i => liftPort d n j x (k,i))) = _
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · rw [lift_slice, if_pos rfl]
  · intro k _ hk
    rw [lift_slice, if_neg hk, map_zero]

theorem portSum_injective : Function.Injective (portSum d n) := by
  intro f g h
  funext j
  apply AddMonoidHom.ext
  intro x
  rw [← portSum_lift d n f, ← portSum_lift d n g, h]

theorem portSum_surjective : Function.Surjective (portSum d n) := by
  intro φ
  refine ⟨fun j => φ.comp (liftPort d n j), ?_⟩
  apply AddMonoidHom.ext
  intro x
  change (∑ j, φ (liftPort d n j (fun i => x (j,i)))) = φ x
  rw [← map_sum]
  apply congrArg φ
  funext t
  rw [Finset.sum_apply, sum_eq_single_of_mem t.1 (mem_univ _)]
  · simp [liftPort]
  · intro j _ hj
    simp [liftPort, Ne.symm hj]

private theorem vanishing (P : Fin n → Label d → Prop) (zero : ∀ j, P j 0)
    (f : Fin n → Dual d) :
    (∀ x : Label (portWidths d n), (∀ j, P j (fun i => x (j,i))) → portSum d n f x = 0) ↔
      ∀ j y, P j y → f j y = 0 := by
  constructor
  · intro h j y hy
    rw [← portSum_lift d n f]
    apply h
    intro k
    rw [lift_slice]
    by_cases hk : k = j
    · subst k
      rw [if_pos rfl]
      exact hy
    · rw [if_neg hk]
      exact zero k
  · intro h x hx
    change (∑ j, f j (fun i => x (j,i))) = 0
    exact sum_eq_zero fun j _ => h j _ (hx j)

variable [Fintype Ω]

theorem portSum_forget (S : Finset (Fin n × Ω)) (f : Fin n → Dual d) :
    portSum d n f ∈ forget (portWidths d n) S ↔ ∀ j, f j ∈ forget d (portSet S j) := by
  have supports (x : Label (portWidths d n)) :
      support (portWidths d n) x ⊆ S ↔ ∀ j, support d (fun i => x (j,i)) ⊆ portSet S j := by
    constructor
    · intro h j i hi
      apply (mem_portSet S j i).mpr
      apply h
      simp only [support, mem_filter, mem_univ, true_and] at hi ⊢
      exact hi
    · rintro h ⟨j,i⟩ hi
      apply (mem_portSet S j i).mp
      apply h j
      simp only [support, mem_filter, mem_univ, true_and] at hi ⊢
      exact hi
  change (∀ x, support (portWidths d n) x ⊆ S → portSum d n f x = 0) ↔ _
  simp only [supports]
  exact vanishing d n (fun j y => support d y ⊆ portSet S j) (by simp [support]) f

theorem portSum_erase (g : Fin n → Flag d) (f : Fin n → Dual d) :
    portSum d n f ∈ erase (portWidths d n) (flagEquiv d n g) ↔ ∀ j, f j ∈ erase d (g j) := by
  change (∀ x, keep (portWidths d n) (flagEquiv d n g) x = true → portSum d n f x = 0) ↔ _
  simp only [port_keep]
  exact vanishing d n (fun j y => keep d (g j) y = true) (by simp [keep]) f

end Noncomputability.Mask
end
end

/- Noncomputability.PortNoise -/
section
/-! # The lattice and size of products of port subgroups -/
namespace Noncomputability.Mask
open scoped Classical

variable {Ω : Type} (d : Ω → ℕ) {n : ℕ} (H K : Fin n → AddSubgroup (Dual d))

theorem mem_bundle (f : Fin n → Dual d) :
    portSum d n f ∈ bundle d H ↔ ∀ i, f i ∈ H i := by
  constructor
  · rintro ⟨g,hg,e⟩
    exact (portSum_injective d n e) ▸ hg
  · exact fun h => ⟨f,h,rfl⟩

theorem bundle_mono : Monotone (bundle d (n := n)) := by
  rintro H K h _ ⟨f,hf,rfl⟩
  exact ⟨f,fun i => h i (hf i),rfl⟩

theorem bundle_inf : bundle d (H ⊓ K) = bundle d H ⊓ bundle d K := by
  ext x
  obtain ⟨f,rfl⟩ := portSum_surjective d n x
  simp only [AddSubgroup.mem_inf, mem_bundle, Pi.inf_apply, forall_and]

theorem bundle_sup : bundle d (H ⊔ K) = bundle d H ⊔ bundle d K := by
  apply le_antisymm _ (sup_le (bundle_mono d le_sup_left) (bundle_mono d le_sup_right))
  rintro _ ⟨f,hf,rfl⟩
  choose a ha b hb eq using fun i =>
    AddSubgroup.mem_sup.mp (show f i ∈ H i ⊔ K i from hf i)
  rw [show f = a + b from funext fun i => (eq i).symm, map_add]
  exact AddSubgroup.add_mem_sup ((mem_bundle d H _).mpr ha) ((mem_bundle d K _).mpr hb)

theorem bundle_top : bundle d (⊤ : Fin n → AddSubgroup (Dual d)) = ⊤ := by
  ext x
  obtain ⟨f,rfl⟩ := portSum_surjective d n x
  simp [mem_bundle]

theorem bundle_bot : bundle d (⊥ : Fin n → AddSubgroup (Dual d)) = ⊥ := by
  ext x
  obtain ⟨f,rfl⟩ := portSum_surjective d n x
  rw [mem_bundle, AddSubgroup.mem_bot, ← map_zero (portSum d n), (portSum_injective d n).eq_iff]
  simp [funext_iff]

variable [Fintype Ω]

theorem bundle_card : Nat.card ↥(bundle d H) = ∏ i, Nat.card ↥(H i) := by
  let E : (∀ i, ↥(H i)) → ↥(bundle d H) :=
    fun f => ⟨portSum d n (fun i => (f i).val), ⟨_,fun i => (f i).property,rfl⟩⟩
  have bij : Function.Bijective E := by
    constructor
    · intro f g eq
      have h : (fun i => (f i).val) = fun i => (g i).val :=
        portSum_injective d n (congrArg Subtype.val eq)
      exact funext fun i => Subtype.ext (congrFun h i)
    · rintro ⟨_,f,hf,rfl⟩
      exact ⟨fun i => ⟨f i,hf i⟩,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective E bij)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_pi]

theorem bundle_erase (g : Fin n → Flag d) :
    bundle d (fun i => erase d (g i)) = erase (portWidths d n) (flagEquiv d n g) := by
  ext x
  obtain ⟨f,rfl⟩ := portSum_surjective d n x
  rw [mem_bundle,portSum_erase]

end Noncomputability.Mask
end

/- Noncomputability.Sampling -/
section
/-!
# The chord and the fair mean in Section IV

The chord requires only a common inclusion probability. For the fair
mean, two complementary pairs of sets give the four-term inequality
directly. Both proofs also work for nonmonotone set functions.
-/

namespace Noncomputability.Sampling
open Finset
variable {I : Type*} [DecidableEq I] (f : Finset I → ℝ)
    (submod : ∀ a b, f (a ∩ b) + f (a ∪ b) ≤ f a + f b)
include submod

/-- Equal inclusion probabilities suffice, without independence of the
indicators or a sign condition on f. -/
theorem chord {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∀ u, 0 ≤ w u) (one : ∑ u, w u = 1)
    (A : Ω → Finset I) (t : ℝ) (marginal : ∀ i, (∑ u, if i ∈ A u then w u else 0) = t)
    (s : Finset I) :
    (1-t) * f ∅ + t * f s ≤ ∑ u, w u * f (s ∩ A u) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [empty_inter, ← sum_mul, one]
    linarith
  | @insert i s hi ih =>
    have step (u : Ω) :
        w u * f (s ∩ A u) + (if i ∈ A u then w u else 0) * (f (insert i s) - f s) ≤
          w u * f (insert i s ∩ A u) := by
      by_cases h : i ∈ A u
      · have e₁ : (insert i s ∩ A u) ∩ s = s ∩ A u := by
          ext j
          simp only [mem_inter, mem_insert]
          tauto
        have e₂ : (insert i s ∩ A u) ∪ s = insert i s := by
          ext j
          simp only [mem_union, mem_insert, mem_inter]
          by_cases e : j = i
          · subst j; simp [h]
          · simp [e]; tauto
        have k := submod (insert i s ∩ A u) s
        rw [e₁,e₂] at k
        rw [if_pos h]
        linarith only [mul_le_mul_of_nonneg_left k (hw u)]
      · have e : insert i s ∩ A u = s ∩ A u := by
          ext j
          by_cases eq : j = i
          · subst j; simp [h]
          · simp [eq]
        rw [e, if_neg h, zero_mul, add_zero]
    have add := sum_le_sum (s := univ) (fun u _ => step u)
    rw [sum_add_distrib, ← sum_mul, marginal] at add
    linarith only [ih, add]

variable [Fintype I]

omit submod in
private def toggle (U : Finset I) : Equiv.Perm (Finset I) where
  toFun s := (s \ U) ∪ (U \ s)
  invFun s := (s \ U) ∪ (U \ s)
  left_inv s := by ext; simp only [mem_sdiff,mem_union]; tauto
  right_inv s := by ext; simp only [mem_sdiff,mem_union]; tauto

omit [Fintype I] in
private theorem pair (U s : Finset I) :
    f (s \ U) + f (s ∪ U) ≤ f s + f (toggle U s) := by
  have h := submod s (toggle U s)
  have meet : s ∩ toggle U s = s \ U := by
    ext
    simp only [toggle, Equiv.coe_fn_mk, mem_inter, mem_union, mem_sdiff]
    tauto
  have join : s ∪ toggle U s = s ∪ U := by
    ext
    simp only [toggle, Equiv.coe_fn_mk, mem_union, mem_sdiff]
    tauto
  rwa [meet, join] at h

theorem fair_mean (U : Finset I) :
    f ∅ + f U + f Uᶜ + f univ ≤ 4 * ((∑ s, f s) / Fintype.card (Finset I)) := by
  let C : Equiv.Perm (Finset I) := ⟨fun s => sᶜ, fun s => sᶜ, compl_compl, compl_compl⟩
  have step (s : Finset I) : f ∅ + f U + f Uᶜ + f univ ≤
      f s + f (toggle U s) + f (C s) + f (toggle U (C s)) := by
    have a := submod (s \ U) (sᶜ \ U)
    have b := submod (s ∪ U) (sᶜ ∪ U)
    have ai : (s \ U) ∩ (sᶜ \ U) = ∅ := by ext; simp; tauto
    have au : (s \ U) ∪ (sᶜ \ U) = Uᶜ := by ext; simp; tauto
    have bi : (s ∪ U) ∩ (sᶜ ∪ U) = U := by ext; simp; tauto
    have bu : (s ∪ U) ∪ (sᶜ ∪ U) = univ := by ext; simp; tauto
    rw [ai,au] at a
    rw [bi,bu] at b
    change _ ≤ f s + f (toggle U s) + f sᶜ + f (toggle U sᶜ)
    linarith only [a,b,pair f submod U s,pair f submod U sᶜ]
  have h := sum_le_sum (s := univ) fun s _ => step s
  have both : ∑ s, f (toggle U (C s)) = ∑ s, f s := (C.trans (toggle U)).sum_comp f
  simp only [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib, both,
    Equiv.sum_comp C f, Equiv.sum_comp (toggle U) f] at h
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith only [h]

/-- At a fixed factor the conditional entropy is a difference of two
values. A common lower bound controls both omitted terms in the fair
mean, as well as the extra copy of the empty-set term. -/
theorem fixed_deficit (U : Finset I) (B : ℝ) (lb : ∀ s, -B ≤ f s) :
    f U - f ∅ ≤ 4 * ((∑ s, f s) / Fintype.card (Finset I)) + 4 * B := by
  linarith only [fair_mean f submod U, lb ∅, lb Uᶜ, lb univ]

end Noncomputability.Sampling
end

/- Noncomputability.NoiseChord -/
section
/-! # Switching a random subset of the port subgroups

Interpolate separately to no noise and to full noise. At a switched
port the sum may fall short of full noise. Charge the binary logarithm
of the missing index at this port only.
-/

namespace Noncomputability.Switching
open Finset
open scoped Classical

variable {n : ℕ} {p : ℝ} (w : Law n p)

theorem patch_chord {X : Type} [Lattice X] (F : (Fin n → X) → ℝ)
    (sub : ∀ A B, F (A ⊓ B) + F (A ⊔ B) ≤ F A + F B)
    (A B : Fin n → X) (ord : A ≤ B ∨ B ≤ A) :
    (1-p) * F A + p * F B ≤ ∑ S, w.mass S * F (patch A B S) := by
  have h (S T : Finset (Fin n)) :
      F (patch A B (S ∩ T)) + F (patch A B (S ∪ T)) ≤
      F (patch A B S) + F (patch A B T) := by
    have step := sub (patch A B S) (patch A B T)
    rcases ord with hab|hba
    · have inf : patch A B S ⊓ patch A B T = patch A B (S ∩ T) := by
        funext i
        by_cases a : i ∈ S <;> by_cases b : i ∈ T <;>
          simp [patch,a,b,inf_eq_left.mpr (hab i),inf_eq_right.mpr (hab i)]
      have sup : patch A B S ⊔ patch A B T = patch A B (S ∪ T) := by
        funext i
        by_cases a : i ∈ S <;> by_cases b : i ∈ T <;>
          simp [patch,a,b,sup_eq_left.mpr (hab i),sup_eq_right.mpr (hab i)]
      rwa [inf,sup] at step
    · have inf : patch A B S ⊓ patch A B T = patch A B (S ∪ T) := by
        funext i
        by_cases a : i ∈ S <;> by_cases b : i ∈ T <;>
          simp [patch,a,b,inf_eq_left.mpr (hba i),inf_eq_right.mpr (hba i)]
      have sup : patch A B S ⊔ patch A B T = patch A B (S ∩ T) := by
        funext i
        by_cases a : i ∈ S <;> by_cases b : i ∈ T <;>
          simp [patch,a,b,sup_eq_left.mpr (hba i),sup_eq_right.mpr (hba i)]
      rwa [inf,sup,add_comm] at step
  have z : patch A B ∅ = A := by ext i; simp [patch]
  have u : patch A B univ = B := by ext i; simp [patch]
  simpa only [id_eq, z, u, univ_inter] using
    Sampling.chord (fun S => F (patch A B S)) h w.mass w.nonneg w.one id p w.marginal univ

theorem mean_charge (r : Fin n → ℕ) :
    (∑ S, w.mass S * ((∑ j ∈ S, r j : ℕ) : ℝ)) = p * ∑ j, (r j : ℝ) := by
  simp only [Nat.cast_sum]
  have h (S : Finset (Fin n)) : w.mass S * ∑ j ∈ S, (r j : ℝ) =
      ∑ j, (if j ∈ S then w.mass S else 0) * (r j : ℝ) := by
    simp [mul_sum,ite_mul]
  simp_rw [h]
  rw [sum_comm]
  simp_rw [← sum_mul, w.marginal, mul_sum]

theorem noise_chord {G : Type} [AddCommGroup G] [Fintype G]
    (F : (Fin n → AddSubgroup G) → ℝ) (mono : Monotone F)
    (sub : ∀ A B, F (A ⊓ B) + F (A ⊔ B) ≤ F A + F B)
    (cost : ∀ A B : Fin n → AddSubgroup G, A ≤ B → ∀ k : ℕ,
      (∏ i, Nat.card ↥(B i)) ≤ (∏ i, Nat.card ↥(A i)) * 2^k → F B ≤ F A + (k : ℝ))
    (A B : Fin n → AddSubgroup G) (r : Fin n → ℕ)
    (index : ∀ i, Nat.card G = Nat.card ↥(A i ⊔ B i) * 2^(r i)) :
    (1-2*p)*F A + p*(F ⊥ + F ⊤) - p * ∑ j, (r j : ℝ) ≤
      ∑ S, w.mass S * F (patch A B S) := by
  have step (S : Finset (Fin n)) :
      F (patch A ⊥ S) + F (patch A ⊤ S) ≤
      F A + F (patch A B S) + ((∑ j ∈ S, r j : ℕ) : ℝ) := by
    have low : patch A ⊥ S ≤ A ⊓ patch A B S := by
      intro i
      by_cases h : i ∈ S <;> simp [patch,h]
    have high : A ⊔ patch A B S ≤ patch A ⊤ S := by
      intro i
      by_cases h : i ∈ S <;> simp [patch,h]
    have size : (∏ i, Nat.card ↥(patch A ⊤ S i)) =
        (∏ i, Nat.card ↥((A ⊔ patch A B S) i)) * 2^(∑ j ∈ S, r j) := by
      have hr : ∑ j ∈ S, r j = ∑ j, if j ∈ S then r j else 0 := by
        simp
      rw [hr, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
      refine prod_congr rfl (fun i _ => ?_)
      by_cases h : i ∈ S
      · simpa [patch,h,Nat.card_eq_fintype_card] using index i
      · simp [patch,h]
    have up := cost _ _ high _ size.le
    linarith only [mono low, up, sub A (patch A B S)]
  have av := sum_le_sum (s := univ) fun S _ => mul_le_mul_of_nonneg_left (step S) (w.nonneg S)
  simp only [mul_add, sum_add_distrib, ← sum_mul, w.one, one_mul, mean_charge] at av
  linarith only [av, patch_chord w F sub A ⊥ (Or.inr bot_le),
    patch_chord w F sub A ⊤ (Or.inl le_top)]

end Noncomputability.Switching
end

/- Noncomputability.CycleMean -/
section
/-! # Averaging the three variants with common outside masks -/
namespace Noncomputability.Switching
open Finset

/-- Take the chord to zero noise on the selected ports. The variant
string is averaged only after the ordinary mask is fixed. -/
theorem cycle_chord {n : ℕ} {p : ℝ} (w : Law n p) {L : Type} [Lattice L] [OrderBot L]
    (F : (Fin n → L) → ℝ) (mono : Monotone F)
    (sub : ∀ H K, F (H ⊓ K) + F (H ⊔ K) ≤ F H + F K)
    (g : Fin n → L) (R : Fin 3 → L) :
    (∑ S, w.mass S * F (patch g (fun _ => R 0 ⊔ R 1 ⊔ R 2) S)) +
      2*((1-p)*F g + p*F ⊥) ≤
      3*((∑ t : Fin n → Fin 3, ∑ S, w.mass S * F (patch g (R ∘ t) S)) / 3^n) := by
  have chord := patch_chord w F sub g ⊥ (Or.inr bot_le)
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left chord (by norm_num))) ?_
  rw [mul_sum, ← sum_add_distrib, sum_comm, sum_div, mul_sum]
  refine sum_le_sum fun S _ => ?_
  have step := mul_le_mul_of_nonneg_left (triple_cycle F mono sub g R S) (w.nonneg S)
  rw [← mul_sum, mul_left_comm 2, ← mul_add, mul_div_assoc, mul_left_comm 3]
  exact step

end Noncomputability.Switching

namespace Noncomputability.Mask
open Switching Finset
open scoped Classical
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8192

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) (n : ℕ)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (R : Fin 3 → Flag d)

omit [DecidableEq Ω] in
private theorem join_patch (g : Flag (portWidths d n)) (t : Fin n → Fin 3)
    (S : Finset (Fin n)) :
    bundle d (patch (fun j => erase d ((flagEquiv d n).symm g j))
      ((fun k => erase d (R k)) ∘ t) S) =
    erase (portWidths d n) (flagEquiv d n (patch ((flagEquiv d n).symm g) (R ∘ t) S)) := by
  rw [← bundle_erase]
  congr 1
  funext j
  by_cases h : j ∈ S <;> simp [patch,h]

include hp hp1 in
theorem cycle_mean (F : AddSubgroup (Dual (portWidths d n)) → ℝ) (mono : Monotone F)
    (sub : ∀ H K, F (H ⊓ K) + F (H ⊔ K) ≤ F H + F K) :
    let D := portWidths d n
    joinedMean d n p R F +
      2*((1-p)*(∑ g, weight D g * F (erase D g)) + p*F ⊥) ≤ 3*switchMean d n p R F := by
  intro D
  obtain ⟨w,hw,avg⟩ := product_switch_average d n p hp hp1 R (fun g => F (erase D g))
  let T (H : Fin n → AddSubgroup (Dual d)) := F (bundle d H)
  have tsub (H K) : T (H ⊓ K) + T (H ⊔ K) ≤ T H + T K := by
    unfold T
    rw [bundle_inf,bundle_sup]
    exact sub _ _
  have dist : (1-p)*(∑ g, weight D g * F (erase D g)) + p*F ⊥ =
      ∑ g, weight D g * ((1-p)*F (erase D g) + p*F ⊥) := by
    have heq (g) : weight D g * ((1-p)*F (erase D g) + p*F ⊥) =
        (1-p)*(weight D g * F (erase D g)) + weight D g * (p*F ⊥) := by ring
    simp only [heq, sum_add_distrib, ← mul_sum, ← sum_mul, weight_sum, one_mul]
  unfold joinedMean switchMean
  rw [avg, dist, mul_sum, ← sum_add_distrib, sum_comm, sum_div, mul_sum]
  refine sum_le_sum fun g _ => ?_
  have h := cycle_chord w T (mono.comp (bundle_mono d)) tsub
    (fun j => erase d ((flagEquiv d n).symm g j)) (fun k => erase d (R k))
  unfold T at h
  simp only [join_patch, bundle_erase, Equiv.apply_symm_apply, bundle_bot, hw] at h
  rw [← mul_sum]
  unfold joinedNoise
  simp only [hw]
  rw [mul_left_comm 2, ← mul_add, mul_div_assoc, mul_left_comm 3]
  exact mul_le_mul_of_nonneg_left h (weight_nonneg D g)

end Noncomputability.Mask
end

/- Noncomputability.ConditionalCycle -/
section
/-! # Conditioning the switched entropy inequalities on a finite ensemble

The entropy of the conditioning label enters through the upper bound
on the entropy of the average state. All entropies are in bits.
-/

namespace Noncomputability.Mask
open Finset

variable {ι B : Type} [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B]
    (E : QIT.Ensemble ι B)

private theorem conditional_floor (D p c : ℝ) (hp : 0 ≤ p) :
    let H := -(∑ x, QIT.xlog2 (E.probs x : ℝ))
    let Δ := D - E.averageState.vonNeumann
    D - (p*(Δ+H) + (1-p)*c) ≤
      ∑ x, (E.probs x : ℝ) * ((1-p)*(D-c) + p*(E.states x).vonNeumann) := by
  have one : ∑ x, (E.probs x : ℝ) = 1 := by exact_mod_cast E.weights_sum
  have scaled := mul_le_mul_of_nonneg_left E.vonNeumann_average_le_shannon_add_sum hp
  dsimp only
  simp only [mul_add, sum_add_distrib, ← sum_mul, one, one_mul,
    mul_left_comm (E.probs _ : ℝ) p, ← mul_sum]
  linarith only [scaled]

/-- Conditioning the first readout costs the label entropy multiplied
by the switch probability. -/
theorem conditional_information (F : QIT.State B → ℝ) (D p c : ℝ) (hp : 0 ≤ p)
    (upper : F E.averageState ≤ D)
    (step : ∀ ρ, (1-p)*(D-c) + p*ρ.vonNeumann ≤ F ρ) :
    let I := F E.averageState - ∑ x, (E.probs x : ℝ) * F (E.states x)
    let H := -(∑ x, QIT.xlog2 (E.probs x : ℝ))
    let Δ := D - E.averageState.vonNeumann
    I ≤ p*(Δ+H) + (1-p)*c := by
  have lower := (conditional_floor E D p c hp).trans (sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (step (E.states x)) (NNReal.coe_nonneg _))
  dsimp only
  linarith only [upper, lower]

/-- The three-way comparison after conditioning, retaining the average
joint output entropy on the right. -/
theorem conditional_cycle (F J : QIT.State B → ℝ) (D p c : ℝ) (hp : 0 ≤ p)
    (upper : F E.averageState ≤ D)
    (step : ∀ ρ, J ρ + 2*((1-p)*(D-c) + p*ρ.vonNeumann) ≤ 3*F ρ) :
    let I := F E.averageState - ∑ x, (E.probs x : ℝ) * F (E.states x)
    let H := -(∑ x, QIT.xlog2 (E.probs x : ℝ))
    let Δ := D - E.averageState.vonNeumann
    3*I - 2*p*(Δ+H) - 2*(1-p)*c ≤ D - ∑ x, (E.probs x : ℝ) * J (E.states x) := by
  have weighted (x : ι) :
      (E.probs x : ℝ) * J (E.states x) +
        2 * ((E.probs x : ℝ) * ((1-p)*(D-c) + p*(E.states x).vonNeumann)) ≤
      3 * ((E.probs x : ℝ) * F (E.states x)) := by
    rw [mul_left_comm 2 (E.probs x : ℝ), mul_left_comm 3 (E.probs x : ℝ), ← mul_add]
    exact mul_le_mul_of_nonneg_left (step (E.states x)) (NNReal.coe_nonneg _)
  have avg := sum_le_sum (s := univ) fun x _ => weighted x
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at avg
  dsimp only
  linarith only [upper, avg, conditional_floor E D p c hp]

end Noncomputability.Mask
end

/- Noncomputability.HalfChord -/
section
/-! # Interpolation from a reference mask to a fixed-index replacement -/

namespace Noncomputability.Switching
open Finset
open scoped Classical

/-- For the lower endpoint use monotonicity. For the upper endpoint
charge the missing index only on the switched coordinates. -/
theorem half_chord {n : ℕ} {p : ℝ} (w : Law n p)
    {G : Type} [AddCommGroup G] [Fintype G]
    (F : (Fin n → AddSubgroup G) → ℝ) (mono : Monotone F)
    (sub : ∀ A B, F (A ⊓ B) + F (A ⊔ B) ≤ F A + F B)
    (cost : ∀ A B : Fin n → AddSubgroup G, A ≤ B → ∀ k : ℕ,
      (∏ i, Nat.card ↥(B i)) ≤ (∏ i, Nat.card ↥(A i)) * 2^k → F B ≤ F A + (k : ℝ))
    (A B : Fin n → AddSubgroup G) (r : ℕ)
    (index : ∀ i, Nat.card G = Nat.card ↥(B i) * 2^r) :
    (1-p)*F A + p*max (F ⊥) (F ⊤ - (n : ℝ)*r) ≤
      ∑ S, w.mass S * F (patch A B S) := by
  rcases le_total (F ⊤ - (n : ℝ)*r) (F ⊥) with h | h
  · rw [max_eq_left h]
    refine (patch_chord w F sub A ⊥ (Or.inr bot_le)).trans ?_
    refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (mono ?_) (w.nonneg S)
    intro i
    by_cases hi : i ∈ S <;> simp [patch, hi]
  rw [max_eq_right h]
  have step (S : Finset (Fin n)) :
      F (patch A ⊤ S) ≤ F (patch A B S) + ((∑ _j ∈ S, r : ℕ) : ℝ) := by
    apply cost
    · intro i
      by_cases hi : i ∈ S <;> simp [patch, hi]
    · have count : (∑ _j ∈ S, r) = ∑ j, if j ∈ S then r else 0 := by simp
      rw [count, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
      refine le_of_eq (prod_congr rfl fun i _ => ?_)
      by_cases hi : i ∈ S
      · simpa [patch, hi, Nat.card_eq_fintype_card] using index i
      · simp [patch, hi]
  have charge := sum_le_sum (s := univ) fun S _ =>
    mul_le_mul_of_nonneg_left (step S) (w.nonneg S)
  simp only [mul_add, sum_add_distrib] at charge
  rw [mean_charge w (fun _ => r), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at charge
  linarith only [charge, patch_chord w F sub A ⊤ (Or.inl le_top)]

end Noncomputability.Switching
end

/- Noncomputability.NoiseRank -/
section
/-! # Index of the combined displacement noise for two masks -/

noncomputable section
namespace Noncomputability.Mask
open scoped Classical

variable {Ω : Type} (d : Ω → ℕ)

private def keptSpace (g : Flag d) : Submodule (ZMod 2) (Label d) :=
  Submodule.pi Set.univ fun i => retained (g i)

/-- The common labels are independent choices from the block intersections. -/
private def splitKept (g h : Flag d) :
    ↥(keptSpace d g ⊓ keptSpace d h) ≃ₗ[ZMod 2]
      (∀ i, ↥(retained (g i) ⊓ retained (h i))) where
  toFun x i := ⟨x.val i, x.property.1 i trivial, x.property.2 i trivial⟩
  invFun y := ⟨fun i => (y i).val, fun i _ => (y i).property.1, fun i _ => (y i).property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def characters : Dual d ≃+ Module.Dual (ZMod 2) (Label d) :=
  AddMonoidHom.toZModLinearMapEquiv 2

variable [Fintype Ω]

private theorem erase_iff (g : Flag d) (φ : Dual d) :
    φ ∈ erase d g ↔ characters d φ ∈ (keptSpace d g).dualAnnihilator := by
  rw [Submodule.mem_dualAnnihilator]
  change (∀ x, keep d g x = true → φ x = 0) ↔ ∀ x ∈ keptSpace d g, φ x = 0
  simp [keep, keptSpace]

/-- Adding the two character groups annihilates exactly the common labels. -/
private def noiseEquiv (g h : Flag d) :
    ↥(erase d g ⊔ erase d h) ≃ ↥(keptSpace d g ⊓ keptSpace d h).dualAnnihilator := by
  refine Equiv.subtypeEquiv (characters d).toEquiv fun φ => ?_
  change φ ∈ erase d g ⊔ erase d h ↔
    characters d φ ∈ (keptSpace d g ⊓ keptSpace d h).dualAnnihilator
  rw [Subspace.dualAnnihilator_inf_eq, AddSubgroup.mem_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨_, (erase_iff d g a).mp ha, _, (erase_iff d h b).mp hb, (map_add _ a b).symm⟩
  · rintro ⟨u, hu, v, hv, huv⟩
    obtain ⟨a, rfl⟩ := (characters d).surjective u
    obtain ⟨b, rfl⟩ := (characters d).surjective v
    exact ⟨_, (erase_iff d g a).mpr hu, _, (erase_iff d h b).mpr hv,
      (characters d).injective ((map_add _ a b).trans huv)⟩

/-- The index of the sum of two displacement groups is the number of labels
retained by both masks. -/
theorem noise_rank {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) (g h : Flag d) :
    Nat.card (Dual d) = Nat.card ↥(erase d g ⊔ erase d h) *
      2^(∑ i, Module.finrank (ZMod 2) ↥(retained (g i) ⊓ retained (h i))) := by
  rw [Nat.card_congr (characters d).toEquiv, Nat.card_congr (noiseEquiv d g h),
    Module.natCard_eq_pow_finrank (K := ZMod 2),
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V :=
      ↥(keptSpace d g ⊓ keptSpace d h).dualAnnihilator),
    Nat.card_zmod, Subspace.dual_finrank_eq, ← pow_add, add_comm,
    ← Subspace.finrank_add_finrank_dualAnnihilator_eq (keptSpace d g ⊓ keptSpace d h),
    (splitKept d g h).finrank_eq, Module.finrank_pi_fintype]

end Noncomputability.Mask
end
end

/- Noncomputability.Replacement -/
section
/-! # Replacing half masks with arbitrary half masks

Dropping the noise at all switched coordinates and completing it to
full noise give two lower bounds. In the second comparison the cost
of completing a switch is exactly one port width in the index bound.
-/
namespace Noncomputability.Mask
open Finset Switching
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1300000

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) (n : ℕ)

theorem half_index (g : Flag d) :
    Nat.card (Dual d) = Nat.card ↥(erase d g) * 2^(width d univ) := by
  have rank (i) : Module.finrank (ZMod 2) ↥(retained (g i) ⊓ retained (g i)) = d i :=
    (congrArg (fun S : Submodule (ZMod 2) (Block (d i)) => Module.finrank (ZMod 2) S)
      (inf_idem (a := retained (g i)))).trans (finrank_retained (g i))
  simpa only [sup_idem, rank, width] using noise_rank d g g

omit [DecidableEq Ω] in
theorem port_width : width (portWidths d n) univ = n * width d univ := by
  simp [width,Fintype.sum_prod_type,portWidths]

variable (F : AddSubgroup (Dual (portWidths d n)) → ℝ)
    (mono : Monotone F)
    (sub : ∀ H K, F (H ⊓ K) + F (H ⊔ K) ≤ F H + F K)
    (cost : ∀ H K : AddSubgroup (Dual (portWidths d n)), H ≤ K → ∀ k : ℕ, Nat.card ↥K ≤ Nat.card ↥H * 2^k → F K ≤ F H + (k : ℝ))

include mono sub cost

theorem replacement {p : ℝ} (w : Law n p) (g h : Fin n → Flag d) :
    let D := portWidths d n
    (1-p)*F (erase D (flagEquiv d n g)) + p*max (F ⊥) (F ⊤ - width D univ) ≤
      ∑ S, w.mass S * F (erase D (flagEquiv d n (patch g h S))) := by
  intro D
  let L (j) := erase d (g j)
  let R (j) := erase d (h j)
  let T (H : Fin n → AddSubgroup (Dual d)) := F (bundle d H)
  have hsub (H K) : T (H ⊓ K) + T (H ⊔ K) ≤ T H + T K := by
    unfold T
    rw [bundle_inf,bundle_sup]
    exact sub _ _
  have step := half_chord w T (mono.comp (bundle_mono d)) hsub
    (fun H K hk k hc => cost _ _ (bundle_mono d hk) k (by rwa [bundle_card,bundle_card]))
    L R (width d univ) (fun j => half_index d (h j))
  have orig : T L = F (erase D (flagEquiv d n g)) := by unfold T L; rw [bundle_erase]
  have mixed (S) : T (patch L R S) = F (erase D (flagEquiv d n (patch g h S))) := by
    have eq : patch L R S = fun j => erase d (patch g h S j) := by
      funext j
      by_cases hj : j ∈ S <;> simp [patch,hj,L,R]
    unfold T
    rw [eq,bundle_erase]
  have bot : T ⊥ = F ⊥ := by unfold T; rw [bundle_bot]
  have top : T ⊤ = F ⊤ := by unfold T; rw [bundle_top]
  simp only [orig,bot,top,mixed] at step
  simpa only [D, port_width, Nat.cast_mul] using step

theorem replacement_mean (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (R : Fin 3 → Flag d) :
    let D := portWidths d n
    (1-p)*(∑ g, weight D g * F (erase D g)) + p*max (F ⊥) (F ⊤ - width D univ) ≤
      ∑ u : Fin n → SwitchFlag d, (∏ j, switchWeight d p (u j)) *
        F (erase D (flagEquiv d n (choice d R ∘ u))) := by
  intro D
  obtain ⟨w,_,eq⟩ := product_switch_average d n p hp hp1 R (fun g => F (erase D g))
  rw [eq, le_div_iff₀ (by positivity)]
  let a := p*max (F ⊥) (F ⊤ - width D univ)
  let c := (1-p)*(∑ g, weight D g * F (erase D g)) + a
  have hc : c * 3^n = ∑ _ : Fin n → Fin 3, c := by simp [mul_comm]
  rw [hc]
  refine sum_le_sum fun t _ => ?_
  have dist (g) : weight D g * ((1-p)*F (erase D g) + a) =
      (1-p)*(weight D g * F (erase D g)) + weight D g * a := by ring
  have h : c = ∑ g, weight D g * ((1-p)*F (erase D g) + a) := by
    simp only [dist,sum_add_distrib, ← mul_sum, ← sum_mul, weight_sum, one_mul, c]
  rw [h]
  refine sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (weight_nonneg D g)
  have bnd := replacement d n F mono sub cost w ((flagEquiv d n).symm g) (R ∘ t)
  simpa only [Equiv.apply_symm_apply] using bnd

end Noncomputability.Mask
end

/- Noncomputability.SpectatorModel -/
section
/-! # A retained state and its maximally mixed spectator -/

namespace Noncomputability.Control
open scoped Matrix

/-- After a relabelling and a unitary change of coordinates, the whole
state consists of the retained state and an independent uniform register. -/
def WithSpectator {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    (ω : QIT.State A) (σ : QIT.State I) (J : Type) [Fintype J] [DecidableEq J] : Prop :=
  ∃ (_ : Nonempty J) (f : A ≃ I × J) (M : Matrix (I × J) (I × J) ℂ),
    Mᴴ * M = 1 ∧
    (ω.reindex f).matrix = M * (σ.prod (QIT.State.maximallyMixed J)).matrix * Mᴴ

end Noncomputability.Control
end


