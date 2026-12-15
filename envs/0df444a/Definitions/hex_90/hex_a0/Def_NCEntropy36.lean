-- Prove2me | Definitions.hex_90.hex_a0.Def_NCEntropy36
-- name    : NCEntropy36
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T08:19:21.666042+00:00
-- url     : https://prove2.me/theorems/90a0f610-3585-51b5-aa83-f72a9e607f07
-- title:
--   The entropy retained by the differences
-- statement:
--   Canceling mutual nominations within a component preserves the relevant conditioning record. Counting the possible original choices bounds the conditional probability of selecting a pivot. Summing over at most six ordered pivot classes bounds the entropy retained by the differences. The resulting comparison loss also accounts for repairing type mismatches, checking equality and preparing fresh output words.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.PivotBits, Noncomputability.PivotClass, Noncomputability.PivotChain, Noncomputability.RetainedBound.

import Definitions.hex_e6.hex_aa.Def_NCEntropy35
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field

/- Noncomputability.PivotBits -/
section
/-! # Entropy charges for at most six pivot classes -/

namespace Noncomputability.Sampling.Pivot.Experiment
open Control Nomination
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096

private theorem rank_bits {Ω : Type} [Fintype Ω] {n m : ℕ}
    (w : Ω → ℝ) (pos : ∀ t, 0 ≤ w t) (one : ∑ t, w t = 1)
    (few : m ≤ 6) (f : Ω → Ranks n m) : bits (law w f) ≤ 3*(n : ℝ) := by
  have size : Fintype.card (Option (Fin m)) ≤ 2^3 := by
    rw [Fintype.card_option, Fintype.card_fin]
    omega
  simpa only [Nat.cast_ofNat] using label_bits w pos one f 3 size

variable {Ω F : Type} [Fintype Ω] {b n m : ℕ} (P : Experiment Ω F b n m)
    (w : Ω → ℝ) (pos : ∀ t, 0 ≤ w t) (one : ∑ t, w t = 1) (few : m ≤ 6)
include pos one few

/-- Each side needs three bits for the rank or its absence, and two
bits for the width. No independence of the labels is required. -/
theorem labels_bits : bits (law w P.labels) ≤ 10*(n : ℝ) := by
  have widths := (observed_pair w pos one P.a P.c).trans
    (add_le_add (width_bits w pos one P.a) (width_bits w pos one P.c))
  have tail := (observed_pair w pos one P.r (fun t => (P.a t,P.c t))).trans
    (add_le_add (rank_bits w pos one few P.r) widths)
  refine (observed_pair w pos one P.l (fun t => (P.r t,P.a t,P.c t))).trans
    ((add_le_add (rank_bits w pos one few P.l) tail).trans_eq ?_)
  ring

/-- The extra tag list costs at most three bits per first port. -/
theorem marks_bits [Fintype F] [DecidableEq F] :
    bits (law w P.marks) ≤ bits (law w P.flag) + 3*(n : ℝ) :=
  (observed_pair w pos one P.flag P.tag).trans (add_le_add le_rfl (rank_bits w pos one few P.tag))

/-- The same bound holds whichever side supplies the pivot. -/
theorem class_deviation_le (k : Fin m) (K d : ℝ)
    (dx : (n : ℝ)*b - given w P.X P.h ≤ d) (dy : (n : ℝ)*b - given w P.Y P.h ≤ d) :
    deviationCost w (P.src k) K P.h P.labels ≤ 3*K + 2*(d + 12*n) := by
  have src_bound : (n : ℝ)*b - given w (P.src k) P.h ≤ d := by
    cases hs : P.side k
    · rw [show P.src k = P.X by funext t; simp [src,hs]]
      exact dx
    · rw [show P.src k = P.Y by funext t; simp [src,hs]]
      exact dy
  unfold deviationCost
  linarith only [src_bound, P.labels_bits w pos one few]

end Noncomputability.Sampling.Pivot.Experiment
end

/- Noncomputability.PivotClass -/
section
/-! # Entropy supplied by the pivots of one class -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace Experiment
variable {Ω F : Type} [Fintype Ω] [Fintype F] [DecidableEq F] {b n m : ℕ}
    (P : Experiment Ω F b n m) (valid : P.valid) (few : m ≤ 6)
    (w : Ω → ℝ) (pos : ∀ t, 0 ≤ w t) (one : ∑ t, w t = 1)
    (K d δ : ℝ) (cost : Partners w P.X P.Y P.σ K)
    (dx : (n:ℝ)*b - given w P.X P.h ≤ d) (dy : (n:ℝ)*b - given w P.Y P.h ≤ d)
    (hδ : 0 ≤ δ) (sparse : P.sparse w δ)
include valid few pos one cost dx dy hδ sparse

/-- Apply the lower side of the selection bound. The public markings
identify the pivot set even though they do not reveal the matching. -/
theorem part_entropy (k : Fin m) :
    (∑ t, w t * P.target k t) -
      (δ * (3*K + 2*(d + 12*n)) + (bits (law w P.flag) + 3*n)) ≤
      given w (P.part k) (P.revealed k) := by
  have oriented : Partners w (P.src k) (P.dst k) (P.perm k) K := by
    unfold src dst perm
    cases hs : P.side k
    · simpa [hs] using cost
    · simpa [hs] using partners_reverse w pos one K P.X P.Y P.σ cost
  have inner (t) : P.I k t ⊆ P.J k t := subset_group (valid t) k
  have mark (s t) (_ : P.U k s = P.U k t) (e : P.marks s = P.marks t) :
      P.I k s = P.I k t := by
    obtain ⟨ef,et⟩ := Prod.mk.inj e
    unfold I E
    rw [ef,et]
  have sel := (class_selection w pos one (P.src k) (P.dst k) (P.perm k) K oriented
    P.h P.labels (P.J k) (P.drawAt k) (P.U k) (P.class_info valid k)
    P.marks (P.I k) inner mark δ hδ (rare_relabel w P.record (P.I k) δ (sparse k) _
      (by
        intro s t e
        simp only [record, Prod.mk.injEq] at e
        obtain ⟨ex,ey,es,eh,el⟩ := e
        simp only [src,dst,perm,ex,ey,es,eh,el]))).2.2
  have budget : selectedMean w (P.I k) (budgetAt (P.perm k) (P.J k) (P.drawAt k)) =
      ∑ t, w t * P.target k t := by
    refine sum_congr rfl fun t _ => congrArg (w t * ·) (sum_congr rfl fun i hi => ?_)
    exact if_pos (inner t hi)
  rw [budget] at sel
  refine le_trans ?_ (sel.trans (P.pivot_entropy valid k w pos one))
  rw [← sub_add_eq_sub_sub]
  exact sub_le_sub_left (add_le_add (mul_le_mul_of_nonneg_left
    (P.class_deviation_le w pos one few k K d dx dy) hδ) (P.marks_bits w pos one few)) _

end Experiment

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.PivotChain -/
section
/-! # Summing conditional entropy contributions of successive pivots -/

namespace Noncomputability.Sampling
open Control

/-- Sum the entropy contributions in pivot order. The public labels
and all earlier pivots are available at each step. The final decoder
then bounds the total by the uncertainty in Y given Z. -/
theorem pivot_chain {Ω O W G V : Type} [Fintype Ω] [Fintype O] [DecidableEq O]
    [Fintype W] [DecidableEq W] [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V]
    {m : ℕ} (w : Ω → ℝ) (pos : ∀ t, 0 ≤ w t) (one : ∑ t, w t = 1)
    (Z : Ω → O) (Y : Ω → W) (g : Ω → G) (D : Fin m → Ω → V) (r : Fin m → ℝ)
    (decode : ∀ s t, Z s = Z t → g s = g t → Y s = Y t → ∀ j, D j s = D j t)
    (step : ∀ j : Fin m, r j ≤ given w (D j)
      (fun t => (Z t,g t,fun i : Fin j.val => D (Fin.castLE j.isLt.le i) t))) :
    (∑ j, r j) ≤ given w Y Z := by
  let side (t) := (Z t,g t)
  let first (l : ℕ) (hl : l ≤ m) (t : Ω) (i : Fin l) := D (Fin.castLE hl i) t
  have initial (l : ℕ) (hl : l ≤ m) :
      (∑ i : Fin l, r (Fin.castLE hl i)) ≤ given w (first l hl) side := by
    induction l with
    | zero =>
      rw [Fin.sum_univ_zero, given, sub_nonneg]
      exact determined_bits w pos one _ _ fun _ _ h => (Prod.mk.inj h).1
    | succ l ih =>
      let j : Fin m := ⟨l,hl⟩
      let prev := first l j.isLt.le
      have next : r j ≤ given w (D j) (fun t => (prev t,side t)) := by
        refine (step j).trans (given_le w pos one _ _ _ _ ?_ (fun _ _ _ h => h))
        intro s t h
        obtain ⟨hz,rest⟩ := Prod.mk.inj h
        exact Prod.ext (Prod.mk.inj rest).2 (Prod.ext hz (Prod.mk.inj rest).1)
      rw [Fin.sum_univ_castSucc]
      refine (add_le_add (ih j.isLt.le) next).trans ?_
      rw [← given_chain w pos one prev (D j) side]
      refine given_le w pos one _ _ _ _ (fun _ _ h => h) ?_
      intro s t _ h
      exact Prod.ext (funext fun i => congrFun h i.castSucc) (congrFun h (Fin.last l))
  refine (initial m le_rfl).trans (given_le w pos one _ _ _ _ ?_ ?_)
  · exact fun _ _ h => (Prod.mk.inj h).1
  · intro s t h hy
    exact funext (decode s t (Prod.mk.inj h).1 (Prod.mk.inj h).2 hy)

end Noncomputability.Sampling
end

/- Noncomputability.RetainedBound -/
section
/-! # Entropy retained by ordered comparisons -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- Retained entropy in (B9) before geometrically counting the pivots.
The assumptions about the labels are deterministic ordering and the
conditional probability bound (B8), with no entropy premise for differences. -/
theorem retained_bound {Ω F : Type} [Fintype Ω] [Fintype F] [DecidableEq F] {b n m : ℕ}
    (P : Experiment Ω F b n m) (valid : P.valid) (few : m ≤ 6)
    (w : Ω → ℝ) (pos : ∀ t, 0 ≤ w t) (one : ∑ t, w t = 1)
    (K d δ : ℝ) (cost : Partners w P.X P.Y P.σ K)
    (dx : (n:ℝ)*b - given w P.X P.h ≤ d) (dy : (n:ℝ)*b - given w P.Y P.h ≤ d)
    (hδ : 0 ≤ δ) (sparse : P.sparse w δ) :
    (∑ t, w t * ∑ k, P.target k t) -
      m * (δ * (3*K + 2*(d + 12*n)) + (bits (law w P.flag) + 3*n)) ≤ given w P.W P.Z := by
  let e := δ * (3*K + 2*(d + 12*n)) + (bits (law w P.flag) + 3*n)
  let r := fun k => (∑ t, w t * P.target k t) - e
  have decoder (s t) (_ : P.Z s = P.Z t) (et : P.tag s = P.tag t) (ew : P.W s = P.W t)
      (j : Fin m) : P.part j s = P.part j t := by
    unfold Experiment.part
    rw [et,ew]
  have lower := pivot_chain w pos one P.Z P.W P.tag P.part r decoder
    (P.part_entropy valid few w pos one K d δ cost dx dy hδ sparse)
  unfold r at lower
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_comm] at lower
  simpa only [← mul_sum,e] using lower

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.ComparisonBound -/
section
/-! # The comparison loss for a common ordered pivot assignment -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace Test
variable {D Ω : Type} [Fintype D] [DecidableEq D] [Fintype Ω] {b n Δ : ℕ}
    (T : Test D b n Δ) {q κ : ℝ} (valid : T.Valid q κ) (π : Rule b n) (K : ℝ)
    (routes : Routes (law T.base (fun d => (T.X d,T.Y d))) π K)
    (f : Ω → Noncomputability.Sampling.Nomination.Trial D n) (side : Fin 6 → Bool) (l r tag : Ω → Ranks n 6)
    (u : Ω → ℝ) (nn : ∀ t, 0 ≤ u t) (one : ∑ t, u t = 1) (ext : law u f = T.w)
    (ordered : (T.lift π f side l r tag).valid) (δ : ℝ) (hδ : 0 ≤ δ)
    (rare : (T.lift π f side l r tag).sparse u δ)
include valid routes nn one ext ordered hδ rare

/-- The auxiliary labels are discarded before evaluating the entropy.
Each pivot contributes its remaining width, up to the explicit error. -/
theorem difference_bound :
    (∑ t, u t * ∑ k, (T.lift π f side l r tag).target k t) -
      6 * (δ * (3*K + 2*(T.defect + 12*n)) + (2*(n:ℝ)*QIT.log2 ((Δ:ℝ)+3) + 3*n)) ≤
      given T.w T.W T.O := by
  let P := T.lift π f side l r tag
  let z := fun t => (P.X t,P.Y t)
  have joint : law u z = law T.base (fun d => (T.X d,T.Y d)) :=
    T.lift_joint valid π f side l r tag u ext
  have cost : Partners u P.X P.Y P.σ K :=
    partners_of_routes u nn one z π K (joint.symm ▸ routes)
  obtain ⟨dx,dy,flags,eq⟩ := T.lift_law valid π f side l r tag u ext
  have kept := retained_bound P ordered le_rfl u nn one K T.defect δ cost dx dy hδ rare
  norm_num only [Nat.cast_ofNat] at kept
  rw [← eq]
  refine le_trans ?_ kept
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (add_le_add flags le_rfl)) (by norm_num)) _

/-- The two Shannon entropy terms concern exactly the same set of trials. -/
theorem classical_comparison :
    given T.w T.V T.O - given T.w T.W T.O ≤
      T.charge π - (∑ t, u t * ∑ k, (T.lift π f side l r tag).target k t) +
        overhead n Δ K T.defect q κ δ := by
  have recover := T.recovery valid π K routes
  have keep := T.difference_bound valid π K routes f side l r tag u nn one ext ordered δ hδ rare
  unfold overhead
  linarith only [recover,keep]

/-- The comparison loss before insertion of the fresh bits. The auxiliary
sample space and labels enter the bound, but the matrix identity involves
only the original arrays, flags, ordinary reports and differences. -/
theorem comparison_bound {B : Type} [Fintype B] [DecidableEq B]
    (ρ : QIT.State (Arrays b n × (Differences b n × B)))
    (Φ : QIT.Channel (Differences b n × B) (Differences b n × Observed b n))
    (joint : (((QIT.Channel.idChannel (Arrays b n)).prod Φ).applyState ρ).matrix =
      Matrix.diagonal (fun z => (law T.w (fun t => (T.V t,T.W t,T.O t)) z : ℂ))) :
    ρ.vonNeumann - ρ.marginalB.vonNeumann ≤
      T.charge π - (∑ t, u t * ∑ k, (T.lift π f side l r tag).target k t) +
        overhead n Δ K T.defect q κ δ := by
  exact (T.quantum_comparison valid ρ Φ joint).trans
    (T.classical_comparison valid π K routes f side l r tag u nn one ext ordered δ hδ rare)

end Test

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.AuxiliaryRanks -/
section
/-! # The original nomination law is the marginal of the augmented sample -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace Test
variable {D : Type} [Fintype D] {n Δ b : ℕ} (T : Test D b n Δ) {q κ : ℝ}
    (v : T.Valid q κ)

include v in
theorem aux_nonneg (s : Aug D n) : 0 ≤ T.auxMass s :=
  div_nonneg (mass_nonneg T.base v.pos v.hp v.hr _) (by positivity)

omit [Fintype D] in
private theorem row_total (t : Noncomputability.Sampling.Nomination.Trial D n) : (∑ l, T.auxMass (t,l)) = T.w t := by
  have hn : (Fintype.card (Ranks n 6) : ℝ) ≠ 0 := by positivity
  change (∑ _ : Ranks n 6, T.w t / Fintype.card (Ranks n 6)) = T.w t
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel₀ (T.w t) hn

include v in
theorem aux_one : ∑ s, T.auxMass s = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [row_total]
  exact nominal_one T.base v.one T.p T.r v.pp v.rr

theorem aux_law [DecidableEq D] :
    law T.auxMass Prod.fst = T.w := by
  funext t
  rw [law,Fintype.sum_prod_type]
  rw [sum_eq_single_of_mem t (mem_univ _)]
  · simp only [if_true]
    exact T.row_total t
  · intro u _ ne
    simp [ne]

end Test

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.Wipe -/
section
/-! # Cancelling executed pairs preserves the post-erasure widths -/

namespace Noncomputability.Sampling.Pivot
open Nomination Finset
open scoped Classical

variable {D : Type} {n Δ : ℕ} {G : Nomination.Graph n Δ} {t t' : Noncomputability.Sampling.Nomination.Trial D n}
    {C : Edges n} (hc : ∀ e ∈ C, executes G t e.1 e.2)

include hc

/-- Outside the cancelled comparisons every execution remains unchanged.
A port in an executed pair can have no other nominee. -/
theorem executes_wipe (i j : Fin n) :
    executes G (wipe t C) i j ↔ executes G t i j ∧ (i,j) ∉ C := by
  by_cases hi : i ∈ C.image Prod.fst
  · have hit (h : executes G t i j) : (i,j) ∈ C := by
      obtain ⟨⟨x,y⟩,he,eq⟩ := mem_image.mp hi
      change x = i at eq
      subst x
      have same : y = j := Sum.inr.inj ((hc _ he).2.2.1.symm.trans h.2.2.1)
      exact same ▸ he
    exact iff_of_false (by simp only [executes, wipe, if_pos hi]; simp) (fun h => h.2 (hit h.1))
  by_cases hj : j ∈ C.image Prod.snd
  · have hit (h : executes G t i j) : (i,j) ∈ C := by
      obtain ⟨⟨x,y⟩,he,eq⟩ := mem_image.mp hj
      change y = j at eq
      subst y
      have same : x = i := Sum.inr.inj ((hc _ he).2.2.2.symm.trans h.2.2.2)
      exact same ▸ he
    exact iff_of_false (by simp only [executes, wipe, if_pos hj]; simp) (fun h => h.2 (hit h.1))
  have out : (i,j) ∉ C := fun e => hi (mem_image_of_mem Prod.fst e)
  simp only [executes, wipe, if_neg hi, if_neg hj, out, not_false_eq_true, and_true]

/-- Resetting the cancelled ports to zero preserves their observed
widths, since each was erased before the cancellation. -/
theorem wipe_post :
    post (firstW (wipe t C)) (erasedX G (wipe t C)) = post (firstW t) (erasedX G t) ∧
    post (secondW (wipe t C)) (erasedY G (wipe t C)) = post (secondW t) (erasedY G t) := by
  constructor
  · funext i
    by_cases hi : i ∈ C.image Prod.fst
    · obtain ⟨e,he,eq⟩ := mem_image.mp hi
      have old : i ∈ erasedX G t := eq ▸ mem_filter.mpr ⟨mem_univ _, e.2, hc e he⟩
      simp only [post, firstW, wipe, if_pos hi, if_pos old]
      simp [width]
    · have out (j) : (i,j) ∉ C := fun e => hi (mem_image_of_mem Prod.fst e)
      have same : i ∈ erasedX G (wipe t C) ↔ i ∈ erasedX G t := by
        simp only [erasedX, mem_filter, executes_wipe hc, out, not_false_eq_true, and_true]
      simp only [post, same]
      simp only [firstW, wipe, if_neg hi]
  · funext j
    by_cases hj : j ∈ C.image Prod.snd
    · obtain ⟨e,he,eq⟩ := mem_image.mp hj
      have old : j ∈ erasedY G t := eq ▸ mem_filter.mpr ⟨mem_univ _, e.1, hc e he⟩
      simp only [post, secondW, wipe, if_pos hj, if_pos old]
      simp [width]
    · have out (i) : (i,j) ∉ C := fun e => hj (mem_image_of_mem Prod.snd e)
      have same : j ∈ erasedY G (wipe t C) ↔ j ∈ erasedY G t := by
        simp only [erasedY, mem_filter, executes_wipe hc, out, not_false_eq_true, and_true]
      simp only [post, same]
      simp only [secondW, wipe, if_neg hj]

/-- Recording the cancelled edge set is enough to recover both
nomination lists and the complete original trial. -/
theorem wipe_inj (hc' : ∀ e ∈ C, executes G t' e.1 e.2)
    (eq : wipe t C = wipe t' C) : t = t' := by
  refine Prod.ext (Prod.mk.inj eq).1 (Prod.ext ?_ ?_)
  · funext i
    by_cases hi : i ∈ C.image Prod.fst
    · obtain ⟨e,he,rfl⟩ := mem_image.mp hi
      exact (hc _ he).2.2.1.trans (hc' _ he).2.2.1.symm
    · simpa only [wipe, if_neg hi] using congrFun (Prod.mk.inj (Prod.mk.inj eq).2).1 i
  · funext j
    by_cases hj : j ∈ C.image Prod.snd
    · obtain ⟨e,he,rfl⟩ := mem_image.mp hj
      exact (hc _ he).2.2.2.trans (hc' _ he).2.2.2.symm
    · simpa only [wipe, if_neg hj] using congrFun (Prod.mk.inj (Prod.mk.inj eq).2).2 j

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.CancelRecord -/
section
/-! # Preserving the entire conditioning record under component cancellation -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace Test
variable {D : Type} [Fintype D] {n Δ b : ℕ} (T : Test D b n Δ) {q κ : ℝ}
    (v : T.Valid q κ) (arrows : T.LocalArrows)
include v arrows

/-- Equality checks do not enter the ordinary edge set. They remain
unchanged because none can use a port of a cancelled arrow. -/
theorem arrows_wipe (t : Noncomputability.Sampling.Nomination.Trial D n) (C : Edges n) (sub : C ⊆ T.arrows t.2) :
    T.arrows (wipe t C).2 = T.arrows t.2 \ C := by
  obtain ⟨A,rule⟩ := arrows
  have hc : ∀ e ∈ C, executes T.G t e.1 e.2 := fun e he => v.executed t e (sub he)
  ext e
  rw [rule (wipe t C), mem_sdiff, rule t, executes_wipe hc, ← and_assoc]

variable (π : Rule b n) (P : Policy n)

/-- On the removed component the new isolated vertices read their old
labels from the auxiliary choices. Every other vertex consults the same
component and the same surviving widths as before. -/
theorem erase_labels (s : Aug D n) (C : Edges n)
    (hc : Component (T.σ π s.1.1) (T.arrows s.1.2) C) :
    T.rawLabel π P (T.erasePiece π P C s) = T.rawLabel π P s := by
  have used : ∀ e ∈ C, executes T.G s.1 e.1 e.2 := fun e he => v.executed s.1 e (hc.sub he)
  have widths : T.left (wipe s.1 C) = T.left s.1 ∧ T.right (wipe s.1 C) = T.right s.1 :=
    wipe_post used
  have base : (wipe s.1 C).1 = s.1.1 := rfl
  funext j
  change T.rawLabel π P (T.erasePiece π P C s) j = _
  conv_lhs =>
    unfold rawLabel
    simp only [erasePiece, piece, base, T.arrows_wipe v arrows s.1 C hc.sub, widths.1, widths.2]
  by_cases hit : j ∈ vertices (T.σ π s.1.1) C
  · simp [cluster_removed hc hit,hit]
  · rw [cluster_away hc hit,if_neg hit]
    rfl

theorem erase_record (s : Aug D n) (C : Edges n)
    (hc : Component (T.σ π s.1.1) (T.arrows s.1.2) C) :
    (T.experiment π P).record (T.erasePiece π P C s) = (T.experiment π P).record s := by
  let s' := T.erasePiece π P C s
  have used : ∀ e ∈ C, executes T.G s.1 e.1 e.2 := fun e he => v.executed s.1 e (hc.sub he)
  have widths : T.left s'.1 = T.left s.1 ∧ T.right s'.1 = T.right s.1 := wipe_post used
  have base : s'.1.1 = s.1.1 := rfl
  have raw : T.rawLabel π P s' = T.rawLabel π P s := T.erase_labels v arrows π P s C hc
  have labels : T.labelAt π P s' = T.labelAt π P s := by
    funext j
    simp only [labelAt, raw, base, widths.1, widths.2]
  change (T.experiment π P).record s' = _
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
  exact Prod.ext labels (Prod.ext (funext fun j => congrFun labels _) (Prod.ext widths.1 widths.2))

end Test

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.Near -/
section
/-! # The number of connected sets of up to three arrows through a vertex -/

namespace Noncomputability.Sampling.Pivot
open Finset

variable {n Δ : ℕ} {G : Nomination.Graph n Δ} {σ : Equiv.Perm (Fin n)}
    {i : Fin n} {C : Edges n}

private theorem incident_mem (hp : Possible G C) {e : Fin n × Fin n}
    (he : e ∈ C) (hi : i ∈ ends σ e) : e ∈ incidentList G σ i := by
  obtain ⟨j,k⟩ := e
  obtain ⟨first,second⟩ := hp (j,k) he
  rcases mem_insert.mp hi with rfl | hi
  · exact mem_union_left _ (mem_image.mpr ⟨k,first,rfl⟩)
  · obtain rfl := mem_singleton.mp hi
    apply mem_union_right
    simp only [σ.apply_symm_apply]
    exact mem_image.mpr ⟨j,second,rfl⟩

/-- A frontier step either increases the size by one or has already
reached the whole connected set. -/
private theorem extend_one (hp : Possible G C) (conn : Connected σ C)
    (A : Edges n) (sub : A ⊆ C) (ne : A.Nonempty) :
    ∃ B ∈ extensions G σ A, B ⊆ C ∧ B.Nonempty ∧ min C.card (A.card+1) ≤ B.card := by
  by_cases h : A = C
  · subst A
    exact ⟨C, mem_insert_self _ _, Subset.rfl, ne, min_le_left _ _⟩
  obtain ⟨e,he,i,hi,hit⟩ := conn A sub ne h
  obtain ⟨hc,ha⟩ := mem_sdiff.mp he
  refine ⟨insert e A, mem_insert_of_mem ?_, insert_subset hc sub, insert_nonempty _ _, ?_⟩
  · exact mem_biUnion.mpr ⟨i,hit,mem_image.mpr ⟨e,incident_mem hp hc hi,rfl⟩⟩
  · rw [card_insert_of_notMem ha]
    exact min_le_right _ _

/-- Every connected candidate through i is on the list. -/
theorem mem_nearby (hp : Possible G C) (conn : Connected σ C)
    (short : C.card ≤ 3) (hi : i ∈ vertices σ C) : C ∈ nearby G σ i := by
  obtain ⟨e,he,hit⟩ := mem_biUnion.mp hi
  obtain ⟨A,hA,sub,ne,ha⟩ :=
    extend_one hp conn {e} (singleton_subset_iff.mpr he) (singleton_nonempty _)
  obtain ⟨B,hB,subB,_,hb⟩ := extend_one hp conn A sub ne
  have eq : B = C := by
    apply eq_of_subset_of_card_le subB
    rw [card_singleton] at ha
    omega
  subst B
  exact mem_biUnion.mpr ⟨A,mem_biUnion.mpr
    ⟨{e},mem_image.mpr ⟨e,incident_mem hp he hit,rfl⟩,hA⟩,hB⟩

private theorem union_bound {α β : Type} [DecidableEq β] (s : Finset α)
    (f : α → Finset β) (m : ℕ) (h : ∀ x ∈ s, (f x).card ≤ m) :
    (s.biUnion f).card ≤ s.card * m := by
  refine card_biUnion_le.trans ?_
  simpa only [sum_const, smul_eq_mul] using sum_le_sum h

private theorem incident_card (G : Nomination.Graph n Δ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (incidentList G σ i).card ≤ 2*Δ := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (G.first_degree i))
    (card_image_le.trans (G.second_degree (σ i))))

private theorem extensions_card (G : Nomination.Graph n Δ) (σ : Equiv.Perm (Fin n))
    {A : Edges n} {m : ℕ} (size : A.card ≤ m) :
    (extensions G σ A).card ≤ 1 + (m*2)*(2*Δ) := by
  have verts : (vertices σ A).card ≤ m*2 :=
    (union_bound A (ends σ) 2 (fun _ _ => card_le_two)).trans (Nat.mul_le_mul_right _ size)
  unfold extensions
  refine (card_insert_le _ _).trans ?_
  rw [Nat.add_comm _ 1]
  exact Nat.add_le_add_left
    ((union_bound _ _ (2*Δ) (fun i _ => card_image_le.trans (incident_card G σ i))).trans
      (Nat.mul_le_mul_right _ verts)) _

private theorem extended_size {A B : Edges n} (mem : B ∈ extensions G σ A) :
    B.card ≤ A.card + 1 := by
  rcases mem_insert.mp mem with rfl | h
  · exact Nat.le_succ _
  obtain ⟨_,_,he⟩ := mem_biUnion.mp h
  obtain ⟨e,_,rfl⟩ := mem_image.mp he
  exact card_insert_le _ _

/-- A cubic bound independent of the array length and the matching. -/
theorem card_nearby (G : Nomination.Graph n Δ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (nearby G σ i).card ≤ nearCount Δ := by
  let S := (incidentList G σ i).image (fun e => ({e} : Edges n))
  have single (A) (h : A ∈ S) : A.card ≤ 1 := by
    obtain ⟨e,_,rfl⟩ := mem_image.mp h
    exact (card_singleton e).le
  have pair (A) (h : A ∈ S.biUnion (extensions G σ)) : A.card ≤ 2 := by
    obtain ⟨B,hB,hA⟩ := mem_biUnion.mp h
    exact (extended_size hA).trans (Nat.succ_le_succ (single B hB))
  have first : S.card ≤ 2*Δ := card_image_le.trans (incident_card G σ i)
  have second := (union_bound S (extensions G σ) (1 + 2*(2*Δ))
    (fun A h => extensions_card G σ (single A h))).trans (Nat.mul_le_mul_right _ first)
  exact (union_bound _ (extensions G σ) (1 + 4*(2*Δ))
    (fun A h => extensions_card G σ (pair A h))).trans (Nat.mul_le_mul_right _ second)

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.SeedFiber -/
section
/-! # Counting the forgotten auxiliary labels by component -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {n : ℕ}

/-- A component with at most three arrows touches at most six vertices.
This coarse bound avoids a separate count for loops. -/
theorem vertices_le_six (σ : Equiv.Perm (Fin n)) (C : Edges n) (small : C.card ≤ 3) :
    (vertices σ C).card ≤ 6 := by
  have pair (e) : (ends σ e).card ≤ 2 :=
    (card_insert_le _ _).trans (by rw [card_singleton])
  refine card_biUnion_le.trans ((sum_le_sum fun e _ => pair e).trans ?_)
  rw [sum_const,smul_eq_mul]
  omega

/-- At fixed cancelled outcome and fixed component, a preimage is
determined by the old auxiliary labels on the affected vertices. -/
theorem seed_fiber {D : Type} (F : Finset (Aug D n)) (σ : Equiv.Perm (Fin n))
    (C : Edges n) (small : C.card ≤ 3)
    (det : ∀ s ∈ F, ∀ t ∈ F, (∀ i ∈ vertices σ C, s.2 i = t.2 i) → s = t) :
    F.card ≤ 7^6 := by
  let encode := fun (s : Aug D n) (i : ↥(vertices σ C)) => s.2 i.val
  have inj : Set.InjOn encode (↑F : Set (Aug D n)) := by
    intro s hs t ht e
    exact det s hs t ht (fun j hj => congrFun e ⟨j,hj⟩)
  refine (card_le_card_of_injOn encode (fun _ _ => mem_univ _) inj).trans ?_
  rw [card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_option, Fintype.card_fin]
  exact Nat.pow_le_pow_right (by decide) (vertices_le_six σ C small)

/-- A uniform bound for each fiber suffices even when the list of
possible components depends on the cancelled outcome. -/
theorem fiber_product {A B : Type} [DecidableEq B] (S : Finset A) (L : Finset B) (f : A → B)
    (d r : ℕ) (size : L.card ≤ d) (maps : ∀ s ∈ S, f s ∈ L)
    (bound : ∀ b ∈ L, (S.filter fun s => f s = b).card ≤ r) :
    S.card ≤ d*r := by
  have eq := sum_fiberwise_of_maps_to maps (fun _ => (1:ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at eq
  rw [← eq]
  refine (sum_le_sum bound).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ size

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.PickedComponent -/
section
/-! # The component of a pivot before breaking cycles -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace Test
variable {D : Type} {n Δ b : ℕ} (T : Test D b n Δ) (π : Rule b n) (P : Policy n)

/-- Both endpoints see the same component, even when the pivot is
recorded by its physical second-port index. -/
theorem picked_component (k : Fin 6) (i : Fin n) (s : Aug D n)
    (hi : i ∈ (T.experiment π P).I k s) :
    let C := T.chosen π (P.side k) i s
    Component (T.σ π s.1.1) (T.arrows s.1.2) C ∧
      T.root π (P.side k) i s.1 ∈ vertices (T.σ π s.1.1) C ∧ C.card ≤ 3 := by
  let σ := T.σ π s.1.1
  let E := T.arrows s.1.2
  change i ∈ subset (P.side k) E (T.tagAt π P s) k at hi
  obtain ⟨e,he,eq⟩ := mem_image.mp hi
  obtain ⟨edge,tag⟩ := mem_filter.mp he
  have tail : e.1 ∈ vertices σ E := mem_biUnion.mpr ⟨e,edge,by simp [ends]⟩
  let C := T.piece π s.1 e.1
  have hc : Component σ E C := cluster_component tail
  have hit : e ∈ C := hc.closed e edge e.1 (by simp [ends]) (cluster_mem tail)
  have joint : T.root π (P.side k) i s.1 ∈ vertices σ C := by
    refine mem_biUnion.mpr ⟨e,hit,?_⟩
    cases h : P.side k <;> simp [h] at eq <;> simp [ends,root,σ,← eq]
  have small : C.card ≤ 3 := by
    by_contra h
    simp [tagAt,show ¬(T.piece π s.1 e.1).card ≤ 3 from h] at tag
  have same : T.chosen π (P.side k) i s = C := component_cluster hc joint
  rw [same]
  exact ⟨hc,joint,small⟩

variable [Fintype D] {q κ : ℝ} (v : T.Valid q κ)
include v

theorem selected_executed (k : Fin 6) (i : Fin n) (s : Aug D n)
    (hi : i ∈ (T.experiment π P).I k s) :
    ∀ e ∈ T.chosen π (P.side k) i s, executes T.G s.1 e.1 e.2 :=
  fun e he => v.executed s.1 e ((T.picked_component π P k i s hi).1.sub he)

end Test

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.CancelFiber -/
section
/-! # Counting all original outcomes of a component cancellation -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace Test
variable {D : Type} [Fintype D] {n Δ b : ℕ} (T : Test D b n Δ) {q κ : ℝ}
    (v : T.Valid q κ) (π : Rule b n) (P : Policy n)
include v

/-- Once the component and the cancelled outcome are fixed, supplying
the auxiliary choices on the cancelled vertices recovers the full trial. -/
theorem erase_inj (C : Edges n) (s t u : Aug D n)
    (hs : C ⊆ T.arrows s.1.2) (ht : C ⊆ T.arrows t.1.2)
    (es : T.erasePiece π P C s = u) (et : T.erasePiece π P C t = u)
    (old : ∀ j ∈ vertices (T.σ π u.1.1) C, s.2 j = t.2 j) : s = t := by
  have eq := es.trans et.symm
  have e : s.1 = t.1 := wipe_inj (G := T.G) (C := C)
    (fun a ha => v.executed s.1 a (hs ha)) (fun a ha => v.executed t.1 a (ht ha))
    (Prod.mk.inj eq).1
  have ds : s.1.1 = u.1.1 := by
    have hd := congrArg (fun z : Aug D n => z.1.1) es
    exact hd
  have dt : t.1.1 = u.1.1 := by
    have hd := congrArg (fun z : Aug D n => z.1.1) et
    exact hd
  refine Prod.ext e (funext fun j => ?_)
  by_cases hj : j ∈ vertices (T.σ π u.1.1) C
  · exact old j hj
  · have same := congrFun (Prod.mk.inj eq).2 j
    simpa only [erasePiece,ds,dt,if_neg hj] using same

/-- The supporting degree bound is independent of the array length.
The relevant neighborhood depends on the base point of the image. -/
theorem erase_count (k : Fin 6) (i : Fin n) (u : Aug D n) :
    (univ.filter (fun s => i ∈ (T.experiment π P).I k s ∧
      T.eraseAt π P (P.side k) i s = u)).card ≤ nearCount Δ * 7^6 := by
  let F := T.eraseAt π P (P.side k) i
  let A := T.chosen π (P.side k) i
  let σ := T.σ π u.1.1
  let x := T.root π (P.side k) i u.1
  let S := univ.filter fun s => i ∈ (T.experiment π P).I k s ∧ F s = u
  refine fiber_product S (nearby T.G σ x) A _ _ (card_nearby T.G σ x) ?_ ?_
  · intro s hs
    obtain ⟨hi,eq⟩ := (mem_filter.mp hs).2
    have base : s.1.1 = u.1.1 := by
      have hd := congrArg (fun z : Aug D n => z.1.1) eq
      exact hd
    have hp : Possible T.G (A s) := fun e he =>
      ⟨(T.selected_executed π P v k i s hi e he).1,(T.selected_executed π P v k i s hi e he).2.1⟩
    obtain ⟨hc,hit,short⟩ := T.picked_component π P k i s hi
    change A s ∈ nearby T.G (T.σ π u.1.1) (if P.side k then (T.σ π u.1.1).symm i else i)
    rw [← base]
    exact mem_nearby hp hc.conn short hit
  · intro C _
    by_cases empty : (S.filter fun s => A s = C) = ∅
    · simp [empty]
    obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr empty
    obtain ⟨hS,hC⟩ := mem_filter.mp hz
    have small : C.card ≤ 3 := hC ▸ (T.picked_component π P k i z (mem_filter.mp hS).2.1).2.2
    have data (s) (hs : s ∈ S.filter fun a => A a = C) :
        C ⊆ T.arrows s.1.2 ∧ T.erasePiece π P C s = u := by
      obtain ⟨inS,e⟩ := mem_filter.mp hs
      obtain ⟨hi,eq⟩ := (mem_filter.mp inS).2
      rw [← e]
      exact ⟨(T.picked_component π P k i s hi).1.sub,eq⟩
    refine seed_fiber _ σ C small ?_
    intro s hs t ht old
    exact T.erase_inj v π P C s t u (data s hs).1 (data t ht).1 (data s hs).2 (data t ht).2 old

end Test

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.WipeMass -/
section
/-! # Probability ratio for cancelling a set of executed arrows -/

namespace Noncomputability.Sampling.Pivot
open Nomination Finset

variable {D : Type} {b n Δ : ℕ} {q κ : ℝ} {C : Edges n} {t : Noncomputability.Sampling.Nomination.Trial D n}

/-- Every affected port contributes one factor of q / κ. We do not
divide by an outcome mass, which may be zero. -/
private theorem reset_cost {p : Fin n → Port n → ℝ} (hp : Bounds p q κ) (hκ : 0 < κ)
    (s : Fin n → Port n) (S : Masks n) (hit : ∀ i ∈ S, ∃ j, s i = .inr j) :
    (∏ i, p i (s i)) ≤ (q/κ)^S.card * ∏ i, p i (if i ∈ S then .inl none else s i) := by
  calc
    _ ≤ ∏ i, (if i ∈ S then q/κ else 1) * p i (if i ∈ S then .inl none else s i) := by
      refine prod_le_prod (fun i _ => hp.nonneg i _) ?_
      intro i _
      by_cases hi : i ∈ S
      · obtain ⟨j,he⟩ := hit i hi
        rw [if_pos hi, if_pos hi, he]
        have hq : 0 ≤ q := (hp.nonneg i _).trans (hp.nominate i j)
        refine (hp.nominate i j).trans ?_
        exact (div_mul_cancel₀ q hκ.ne').symm.le.trans
          (mul_le_mul_of_nonneg_left (hp.absent i) (div_nonneg hq hκ.le))
      · simp [hi]
    _ = _ := by
      rw [prod_mul_distrib, ← prod_filter, filter_mem_eq_inter, univ_inter, prod_const]

variable [Fintype D] (T : Test D b n Δ) (valid : T.Valid q κ)
include valid

/-- Executed pairs have distinct endpoints on each side. Thus removing
j comparisons replaces exactly 2j local nomination weights. -/
theorem wipe_mass_pow (hc : ∀ e ∈ C, executes T.G t e.1 e.2) :
    T.w t ≤ (q^2/κ^2)^C.card * T.w (wipe t C) := by
  have fst : (C.image Prod.fst).card = C.card := by
    refine card_image_of_injOn fun x hx y hy eq => Prod.ext eq ?_
    have same := (hc x hx).2.2.1
    rw [eq] at same
    exact Sum.inr.inj (same.symm.trans (hc y hy).2.2.1)
  have snd : (C.image Prod.snd).card = C.card := by
    refine card_image_of_injOn fun x hx y hy eq => Prod.ext ?_ eq
    have same := (hc x hx).2.2.2
    rw [eq] at same
    exact Sum.inr.inj (same.symm.trans (hc y hy).2.2.2)
  have left := reset_cost valid.hp valid.hκ t.2.1 (C.image Prod.fst) (by
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    exact ⟨e.2,(hc e he).2.2.1⟩)
  have right := reset_cost valid.hr valid.hκ t.2.2 (C.image Prod.snd) (by
    intro j hj
    obtain ⟨e,he,rfl⟩ := mem_image.mp hj
    exact ⟨e.1,(hc e he).2.2.2⟩)
  rw [fst] at left
  rw [snd] at right
  have both := mul_le_mul left right (prod_nonneg fun i _ => valid.hr.nonneg i _)
    ((prod_nonneg fun i _ => valid.hp.nonneg i _).trans left)
  refine (mul_le_mul_of_nonneg_left both (valid.pos t.1)).trans_eq ?_
  have factor : (q^2/κ^2)^C.card = (q/κ)^C.card * (q/κ)^C.card := by
    rw [← div_pow, sq, mul_pow]
  rw [factor]
  dsimp only [Test.w, mass, wipe]
  ac_rfl

/-- At least one pair is removed, and each additional factor is at most one. -/
theorem wipe_mass (hq : q ≤ κ) (hc : ∀ e ∈ C, executes T.G t e.1 e.2)
    (nonempty : C.Nonempty) :
    T.w t ≤ (q^2/κ^2) * T.w (wipe t C) := by
  have hq0 : 0 ≤ q := by
    obtain ⟨e,_⟩ := nonempty
    exact (valid.hp.nonneg e.1 _).trans (valid.hp.nominate e.1 e.2)
  have small : q^2/κ^2 ≤ 1 :=
    (div_le_one (pow_pos valid.hκ _)).mpr (pow_le_pow_left₀ hq0 hq _)
  exact (wipe_mass_pow T valid hc).trans (mul_le_mul_of_nonneg_right
    (pow_le_of_le_one (by positivity) small (card_pos.mpr nonempty).ne')
    (mass_nonneg T.base valid.pos valid.hp valid.hr _))

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.ConditionalPivots -/
section
/-! # The conditional pivot estimate of Appendix B -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

private theorem filter_card {A : Type} (S : Finset A) (p : A → Prop)
    {d d' : DecidablePred p} : (@Finset.filter A p d S).card ≤ (@Finset.filter A p d' S).card := by
  rw [Subsingleton.elim d d']

namespace Test
variable {D : Type} [Fintype D] {n Δ b : ℕ} (T : Test D b n Δ) {q κ : ℝ}
    (v : T.Valid q κ) (arrows : T.LocalArrows) (hq : q ≤ κ)
    (π : Rule b n) (P : Policy n)

include v arrows hq

/-- Equation (B8) for any local choice of pivot classes. The auxiliary
labels may depend on the matching and on all the surviving widths.
The statement does not assume an ordering, a cancellation map or a
bound on its multiplicity. -/
theorem conditional_pivots :
    (T.experiment π P).sparse T.auxMass (pivotRate Δ q κ) := by
  intro k
  refine rare_change T.auxMass (T.aux_nonneg v) (T.experiment π P).record _
    (q^2/κ^2) (by positivity) (nearCount Δ * 7^6) (T.eraseAt π P (P.side k))
    ?_ ?_ ?_
  · intro i s hi
    exact T.erase_record v arrows π P s _ (T.picked_component π P k i s hi).1
  · intro i s hi
    have r := wipe_mass T v hq (T.selected_executed π P v k i s hi)
      (T.picked_component π P k i s hi).1.nonempty
    unfold auxMass
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right r (by positivity)
  · intro i u
    exact le_trans (filter_card _ _) (T.erase_count v π P k i u)

end Test

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.TraceOrder -/
section
/-! # The opposite endpoint precedes the pivot -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace Trace
variable {n : ℕ} {σ : Equiv.Perm (Fin n)} {C : Edges n}
    (L : Trace σ C) (simple : Simple C)
include simple

variable (c : Widths n) (small : C.card ≤ 3)
include small

omit simple in
/-- For a tagged arrow the class indicates its side and position.
The modular representation never wraps on a short trace. -/
theorem rank_info {i : Fin C.card} {k : Fin 6} (h : L.rankAt c i = some k) :
    ¬(L.closed ∧ i = L.last) ∧ secondSide k = L.useSecond c ∧
    k.val = if L.useSecond c then 3 + i.val else C.card - 1 - i.val := by
  unfold rankAt at h
  split at h
  · contradiction
  next keep =>
    refine ⟨keep,?_⟩
    cases e : L.useSecond c
    · rw [if_neg (by simp [e])] at h
      obtain rfl := Option.some.inj h
      simp only [secondSide,Bool.false_eq_true,if_false,decide_eq_false_iff_not]
      omega
    · rw [if_pos e] at h
      obtain rfl := Option.some.inj h
      simp only [secondSide,if_true,decide_eq_true_eq]
      omega

/-- The opposite vertex is either unlabelled or earlier in the
selected orientation. In a cycle the last edge has no class. -/
theorem rank_step (i : Fin C.card) (k : Fin 6) (h : L.rankAt c i = some k) :
    if secondSide k then
      L.atVertex c (σ.symm (L.dst i)) = some k ∧ earlier (L.atVertex c (L.src i)) k
    else
      L.atVertex c (L.src i) = some k ∧ earlier (L.atVertex c (σ.symm (L.dst i))) k := by
  obtain ⟨keep,side,value⟩ := L.rank_info c small h
  have pivot := (L.label_pivot simple c i).trans h
  rw [side]
  cases e : L.useSecond c
  · simp only [pivotAt,e,Bool.false_eq_true,if_false] at pivot value ⊢
    refine ⟨pivot,?_⟩
    intro l hl
    unfold atVertex at hl
    split at hl
    · next hit =>
        let j := hit.choose
        have hj : L.pivotAt c j = σ.symm (L.dst i) := hit.choose_spec
        simp only [pivotAt,e,Bool.false_eq_true,if_false] at hj
        have adj : L.dst i = σ (L.src j) := by rw [hj,σ.apply_symm_apply]
        obtain ⟨_,_,vl⟩ := L.rank_info c small (i := j) hl
        rw [if_neg (by simp [e])] at vl
        rcases L.consecutive simple i j adj with step|wrap
        · exact Fin.lt_def.mpr (by omega)
        · exact (keep ⟨wrap.1,wrap.2.1⟩).elim
    · contradiction
  · simp only [pivotAt,e,if_true] at pivot value ⊢
    refine ⟨pivot,?_⟩
    intro l hl
    unfold atVertex at hl
    split at hl
    · next hit =>
        let j := hit.choose
        have hj : L.pivotAt c j = L.src i := hit.choose_spec
        simp only [pivotAt,e,if_true] at hj
        have adj : L.dst j = σ (L.src i) := by rw [← hj,σ.apply_symm_apply]
        obtain ⟨active,_,vl⟩ := L.rank_info c small (i := j) hl
        rw [if_pos e] at vl
        rcases L.consecutive simple j i adj with step|wrap
        · exact Fin.lt_def.mpr (by omega)
        · exact (active ⟨wrap.1,wrap.2.1⟩).elim
    · contradiction

end Trace

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.PathOrdered -/
section
/-! # The path and cycle policy satisfies the order condition -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace Test
variable {D : Type} [Fintype D] {n Δ b : ℕ} (T : Test D b n Δ) {q κ : ℝ}
    (v : T.Valid q κ) (π : Rule b n)
include v

/-- A concrete six-class policy valid on all trials, including
zero-probability trials. -/
theorem path_ordered : (T.experiment π (pathPolicy n)).valid := by
  apply T.local_order v π
  intro σ a c C sc conn ne small _ i j k edge tag
  have existsL := trace_exists sc conn ne
  let L := Classical.choice existsL
  have hh : L.atTail c i = some k := by
    simpa only [pathPolicy,dif_pos existsL] using tag
  let x := L.order.symm ⟨(i,j),edge⟩
  have oi : L.src x = i := by simp only [Trace.src,x,Equiv.apply_symm_apply]
  have oj : L.dst x = j := by simp only [Trace.dst,x,Equiv.apply_symm_apply]
  rw [← oi,L.tag_tail sc] at hh
  have order := L.rank_step sc c small x k hh
  rw [oi,oj] at order
  simpa only [pathPolicy,dif_pos existsL] using order

end Test

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.NetExpectation -/
section
/-! # Averaging pivot credit over nominations and auxiliary labels -/

namespace Noncomputability.Sampling.Pivot.Test
open Finset Nomination Control

variable {D : Type} [Fintype D] [DecidableEq D] {n Δ b : ℕ} (T : Test D b n Δ)

private theorem aux_average (f : Noncomputability.Sampling.Nomination.Trial D n → ℝ) :
    (∑ t, T.w t * f t) = ∑ s, T.auxMass s * f s.1 := by
  rw [← T.aux_law]
  simp only [law, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

/-- The matching is fixed by the base sample before the nominations.
Averaging the pointwise estimate therefore costs at most four times
the expected number of runs, independently of the auxiliary labels. -/
theorem net_expectation {q κ : ℝ} (v : T.Valid q κ) (π : Rule b n) (P : Policy n)
    (h : ∀ s : Aug D n, T.w s.1 ≠ 0 →
      (b:ℝ) * (T.net π s.1 - 4 * ((runs (T.σ π s.1.1) (T.arrows s.1.2)).card : ℝ)) ≤
        ∑ k, (T.experiment π P).target k s) :
    (b:ℝ) * ((∑ t, T.w t * T.net π t) - 4*n*Δ^4*q^8) ≤
      ∑ s, T.auxMass s * ∑ k, (T.experiment π P).target k s := by
  let R (t : Noncomputability.Sampling.Nomination.Trial D n) := ((runs (T.σ π t.1) (T.arrows t.2)).card : ℝ)
  have bound : 4 * (∑ t, T.w t * R t) ≤ 4*n*Δ^4*q^8 := by
    rw [mul_assoc (4:ℝ) _ ((Δ:ℝ)^4), mul_assoc (4:ℝ) _ (q^8)]
    exact mul_le_mul_of_nonneg_left (T.expected_runs v π) (by norm_num)
  calc
    _ ≤ (b:ℝ) * ((∑ t, T.w t * T.net π t) - 4 * (∑ t, T.w t * R t)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left bound _) (by positivity)
    _ = ∑ s, T.auxMass s * ((b:ℝ) * (T.net π s.1 - 4 * R s.1)) := by
      rw [T.aux_average (T.net π), T.aux_average R, mul_sum, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      ring
    _ ≤ _ := by
      refine sum_le_sum fun s _ => ?_
      by_cases hz : T.w s.1 = 0
      · simp [auxMass,hz]
      · exact mul_le_mul_of_nonneg_left (h s hz) (T.aux_nonneg v s)

end Noncomputability.Sampling.Pivot.Test
end

/- Noncomputability.ComponentBound -/
section
/-! # Comparison loss in terms of cycles and endpoint widths -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace Test
variable {D : Type} [Fintype D] [DecidableEq D] {n Δ b : ℕ} (T : Test D b n Δ) {q κ : ℝ}
    (v : T.Valid q κ) (arrows : T.LocalArrows) (binary : T.BinarySecond) (hq : q ≤ κ)
    (π : Rule b n) (K : ℝ) (routes : Routes (law T.base (fun d => (T.X d,T.Y d))) π K)
include v arrows binary hq routes

/-- Equation (B9) with explicit costs. The only distribution in this
statement is the original one, without auxiliary labels. -/
theorem retained_differences :
    (b : ℝ) * ((∑ t, T.w t * T.net π t) - 4 * n * Δ^4 * q^8) -
      6 * (pivotRate Δ q κ * (3*K + 2*(T.defect + 12*n)) +
        (2*(n:ℝ)*QIT.log2 ((Δ:ℝ)+3) + 3*n)) ≤ given T.w T.W T.O := by
  let P := pathPolicy n
  have ordered := T.path_ordered v π
  have sparse := T.conditional_pivots v arrows hq π P
  have rate : 0 ≤ pivotRate Δ q κ := by unfold pivotRate; positivity
  have kept := T.difference_bound v π K routes Prod.fst P.side (T.labelAt π P)
    (fun s j => T.labelAt π P s ((T.σ π s.1.1).symm j)) (T.tagAt π P)
    T.auxMass (T.aux_nonneg v) (T.aux_one v) T.aux_law ordered _ rate sparse
  have count := T.net_expectation v π P (T.path_credit v binary π)
  refine le_trans ?_ kept
  exact sub_le_sub count le_rfl

/-- Equation (B2) for the given joint readout law. The leading term
counts the touched widths, ordinary arrows, cycles and path endpoints.
No choice of pivots or hypothesis on its probability remains. -/
theorem component_bound {B : Type} [Fintype B] [DecidableEq B]
    (ρ : QIT.State (Arrays b n × (Differences b n × B)))
    (Φ : QIT.Channel (Differences b n × B) (Differences b n × Observed b n))
    (joint : (((QIT.Channel.idChannel (Arrays b n)).prod Φ).applyState ρ).matrix =
      Matrix.diagonal (fun z => (law T.w (fun t => (T.V t,T.W t,T.O t)) z : ℂ))) :
    ρ.vonNeumann - ρ.marginalB.vonNeumann ≤
      (b : ℝ) * (∑ t, T.w t * (erasedWidth T.G (T.σ π) t - T.net π t)) +
        overhead n Δ K T.defect q κ (pivotRate Δ q κ) + 4 * n * Δ^4 * q^8 * b := by
  have recover := T.recovery v π K routes
  have kept := T.retained_differences v arrows binary hq π K routes
  refine (T.quantum_comparison v ρ Φ joint).trans ?_
  simp only [mul_sub,sum_sub_distrib]
  unfold charge at recover
  unfold overhead
  linarith only [recover,kept]

end Test

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.EndpointBound -/
section
/-! # Comparison loss when every execution retains the difference -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace Test
variable {D : Type} [Fintype D] [DecidableEq D] {n Δ b : ℕ} (T : Test D b n Δ) {q κ : ℝ}
    (v : T.Valid q κ) (all : T.AllArrows) (binary : T.BinarySecond) (hq : q ≤ κ)
    (π : Rule b n) (K : ℝ) (routes : Routes (law T.base (fun d => (T.X d,T.Y d))) π K)
include v all binary hq routes

/-- Equation (B11) when every execution retains its difference. -/
theorem endpoint_bound {B : Type} [Fintype B] [DecidableEq B]
    (ρ : QIT.State (Arrays b n × (Differences b n × B)))
    (Φ : QIT.Channel (Differences b n × B) (Differences b n × Observed b n))
    (joint : (((QIT.Channel.idChannel (Arrays b n)).prod Φ).applyState ρ).matrix =
      Matrix.diagonal (fun z => (law T.w (fun t => (T.V t,T.W t,T.O t)) z : ℂ))) :
    ρ.vonNeumann - ρ.marginalB.vonNeumann ≤
      (b : ℝ) * (∑ t, T.w t * T.pathLoss π t) +
        overhead n Δ K T.defect q κ (pivotRate Δ q κ) + 4 * n * Δ^4 * q^8 * b := by
  have bound := T.component_bound v (T.all_local all) binary hq π K routes ρ Φ joint
  simp only [T.loss_eq v all π] at bound
  exact bound

end Test

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.ComparisonScale -/
section
/-! # Comparison errors at the physical nomination rate -/

namespace Noncomputability.Sampling.Pivot

theorem comparisonConstant_nonneg (Δ : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    0 ≤ comparisonConstant Δ A := by
  unfold comparisonConstant
  positivity

theorem q_le_kappa {p : ℝ} (hp : 0 < p) (small : 2*p^4 ≤ 1) : p^5 ≤ p/2 := by
  linarith only [mul_le_mul_of_nonneg_left small hp.le]

/-- The two sparsity factors are proportional to p⁸, leaving p⁶ after
paying for the matching error. The choice of word width absorbs the tail. -/
theorem comparison_scale {b n Δ : ℕ} {K d p A X : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (width : (b : ℝ) * p^40 = 2) (hA : 0 ≤ A) (hX : 0 ≤ X)
    (cost : K * p^2 ≤ A * X) (deficit : d * p^2 ≤ A * X) :
    overhead n Δ K d (p^5) (p/2) (pivotRate Δ (p^5) (p/2)) + 4 * n * Δ^4 * (p^5)^8 * b ≤
      comparisonConstant Δ A * (n + p^6 * X) := by
  have nn : 0 ≤ p^6 * X := by positivity
  have hn : (n : ℝ) ≤ n + p^6 * X := le_add_of_nonneg_right nn
  have ratio : (p^5)^2 / (p/2)^2 = 4*p^8 := by field_simp; ring
  have sparse (u : ℝ) (hu : 0 ≤ u) :
      p^8*(3*K + 2*(d + u*n)) ≤ (5*A + 2*u) * (n + p^6 * X) := by
    have hc := mul_le_mul_of_nonneg_left cost (show 0 ≤ p^6 by positivity)
    have hd := mul_le_mul_of_nonneg_left deficit (show 0 ≤ p^6 by positivity)
    have ht := mul_le_mul_of_nonneg_right (pow_le_one₀ hp.le hp1 (n := 8))
      (show 0 ≤ u*n by positivity)
    linarith only [hc,hd,ht,mul_nonneg hu nn,mul_nonneg hA (Nat.cast_nonneg (α := ℝ) n)]
  unfold overhead pivotRate comparisonConstant
  rw [ratio]
  conv_rhs => rw [add_mul,add_mul,add_mul]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (by positivity))
    linarith only [mul_le_mul_of_nonneg_left (le_abs_self (QIT.log2 ((Δ : ℝ) + 3)))
      (Nat.cast_nonneg (α := ℝ) n)]
  · rw [mul_div_assoc,ratio]
    convert mul_le_mul_of_nonneg_left (sparse 6 (by norm_num))
      (show 0 ≤ 24*(Δ:ℝ) by positivity) using 1 <;> ring
  · convert mul_le_mul_of_nonneg_left (sparse 12 (by norm_num))
      (show 0 ≤ 24*((nearCount Δ * 7^6 : ℕ):ℝ) by positivity) using 1 <;> ring
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (by positivity))
    rw [show 4 * (n:ℝ) * Δ^4 * (p^5)^8 * b = (b:ℝ) * p^40 * (4*n*Δ^4) by ring,width]
    exact le_of_eq (by ring)

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.ArrowBound -/
section
/-! # Equation (11) at the specified comparison rates -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace Test
variable {D : Type} [Fintype D] [DecidableEq D] {n Δ b : ℕ} (T : Test D b n Δ)
    {p A X : ℝ} (hp : 0 < p) (small : 2*p^4 ≤ 1) (hp1 : p ≤ 1)
    (width : (b : ℝ) * p^40 = 2) (hA : 0 ≤ A) (hX : 0 ≤ X)
    (v : T.Valid (p^5) (p/2)) (all : T.AllArrows) (binary : T.BinarySecond)
    (π : Rule b n) (K : ℝ) (routes : Routes (law T.base (fun d => (T.X d,T.Y d))) π K)
    (cost : K * p^2 ≤ A * X) (deficit : T.defect * p^2 ≤ A * X)
include hp small hp1 width hA hX v all binary routes cost deficit

/-- Equation (11) with an explicit constant, for the realized matching. -/
theorem arrow_bound {B : Type} [Fintype B] [DecidableEq B]
    (ρ : QIT.State (Arrays b n × (Differences b n × B)))
    (Φ : QIT.Channel (Differences b n × B) (Differences b n × Observed b n))
    (joint : (((QIT.Channel.idChannel (Arrays b n)).prod Φ).applyState ρ).matrix =
      Matrix.diagonal (fun z => (law T.w (fun t => (T.V t,T.W t,T.O t)) z : ℂ))) :
    ρ.vonNeumann - ρ.marginalB.vonNeumann ≤
      (b : ℝ) * (∑ z, law T.base (fun d => (T.X d,T.Y d)) z * T.meanLoss (π z)) +
        comparisonConstant Δ A * (n + p^6 * X) := by
  have main := T.endpoint_bound v all binary (q_le_kappa hp small) π K routes ρ Φ joint
  rw [T.mean_loss,add_assoc] at main
  exact main.trans (add_le_add le_rfl (comparison_scale hp hp1 width hA hX cost deficit))

end Test

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.MovedCard -/
section
/-! # Matching repairs in array coordinates -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- The number of changed array positions is the number of type errors,
independently of the numbering of the ports. -/
theorem moved_card {b n m k : ℕ} (e : Repair.Port m (Fin k) ≃ Fin n) (π : Rule b n)
    (z : Arrays b n) (σ : Fin k → PermutationTest.Perm m)
    (fix : Repair.Repairs (typedRule e π z) σ) :
    (moved (π z) ((e.symm.trans (Repair.typed σ)).trans e)).card =
      Repair.mismatches (typedRule e π z) := by
  rw [← fix.changed]
  let S := (univ.filter fun i => Repair.typed σ i ≠ typedRule e π z i)
  have eq : moved (π z) ((e.symm.trans (Repair.typed σ)).trans e) = S.image e := by
    ext i
    obtain ⟨j,rfl⟩ := e.surjective i
    have image : e j ∈ S.image e ↔ j ∈ S := by
      rw [mem_image]
      simp only [e.injective.eq_iff,exists_eq_right]
    rw [image]
    change e j ∈ (univ.filter fun i => π z i ≠ e (Repair.typed σ (e.symm i))) ↔ j ∈ S
    simp only [S, mem_filter, mem_univ, true_and, typedRule, Equiv.trans_apply,
      Equiv.symm_apply_apply, Ne, Equiv.eq_symm_apply]
    exact not_congr eq_comm
  rw [eq,card_image_of_injective _ e.injective]

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.MovedLoss -/
section
/-! # The stability of the mean component loss -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace Test
variable {D : Type} [Fintype D] {n Δ b : ℕ} (T : Test D b n Δ) {q κ : ℝ} (v : T.Valid q κ)
include v

/-- A one-sided estimate is enough. The two-sided bound follows by
swapping the matchings. This only charges the affected original components. -/
theorem moved_loss (σ τ : Equiv.Perm (Fin n)) :
    T.meanLoss σ ≤ T.meanLoss τ + 2 * Δ * q^2 * (moved σ τ).card := by
  have h (z : Flags n) := mul_le_mul_of_nonneg_left
    (graph_move (T.simple_flags v z) σ τ (fun i => width (z.1 i)) (fun j => width (z.2 j)))
    (T.flagMass_nonneg v z)
  have total := sum_le_sum (s := univ) (fun z _ => h z)
  simp only [mul_add,sum_add_distrib] at total
  exact total.trans (add_le_add le_rfl (T.affected v σ (moved σ τ)))

/-- In either direction the loss changes by at most twice the degree
times the execution rate per changed vertex. -/
theorem abs_moved_loss (σ τ : Equiv.Perm (Fin n)) :
    |T.meanLoss σ - T.meanLoss τ| ≤ 2 * Δ * q^2 * (moved σ τ).card := by
  have eq : moved τ σ = moved σ τ := by ext i; simp [moved,ne_comm]
  have other := T.moved_loss v τ σ
  rw [eq] at other
  rw [abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr (T.moved_loss v σ τ), sub_le_iff_le_add'.mpr other⟩

end Test

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.RepairedBound -/
section
/-! # Comparison loss after repairing type errors -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace Test
variable {D : Type} [Fintype D] [DecidableEq D] {n Δ b : ℕ} (T : Test D b n Δ)
    {p A X : ℝ} (hp : 0 < p) (small : 2*p^4 ≤ 1) (hp1 : p ≤ 1)
    (width : (b : ℝ) * p^40 = 2) (hA : 0 ≤ A) (hX : 0 ≤ X)
    (v : T.Valid (p^5) (p/2)) (all : T.AllArrows) (binary : T.BinarySecond)
    (π : Rule b n) (K : ℝ) (routes : Routes (law T.base (fun d => (T.X d,T.Y d))) π K)
    (cost : K * p^2 ≤ A * X) (deficit : T.defect * p^2 ≤ A * X)
include hp small hp1 width hA hX v all binary routes cost deficit

/-- Replace the realized matching by any repair preserving the
correct types. The mismatch term uses the same array law as (9). -/
theorem repaired_bound {m k : ℕ} (e : Repair.Port m (Fin k) ≃ Fin n)
    (σ : Arrays b n → Fin k → PermutationTest.Perm m)
    (fix : ∀ z, Repair.Repairs (typedRule e π z) (σ z))
    {B : Type} [Fintype B] [DecidableEq B]
    (ρ : QIT.State (Arrays b n × (Differences b n × B)))
    (Φ : QIT.Channel (Differences b n × B) (Differences b n × Observed b n))
    (joint : (((QIT.Channel.idChannel (Arrays b n)).prod Φ).applyState ρ).matrix =
      Matrix.diagonal (fun z => (law T.w (fun t => (T.V t,T.W t,T.O t)) z : ℂ))) :
    ρ.vonNeumann - ρ.marginalB.vonNeumann ≤
      (b : ℝ) * (∑ z, law T.base (fun d => (T.X d,T.Y d)) z *
        T.meanLoss ((e.symm.trans (Repair.typed (σ z))).trans e)) +
      (2 * Δ * p^10 * b) * (∑ z, law T.base (fun d => (T.X d,T.Y d)) z *
        Repair.mismatches (typedRule e π z)) + comparisonConstant Δ A * (n + p^6 * X) := by
  have h := T.arrow_bound hp small hp1 width hA hX v all binary π K routes cost deficit ρ Φ joint
  refine h.trans (add_le_add ?_ le_rfl)
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  have move := T.moved_loss v (π z) ((e.symm.trans (Repair.typed (σ z))).trans e)
  rw [moved_card e π z (σ z) (fix z)] at move
  have pos : 0 ≤ law T.base (fun d => (T.X d,T.Y d)) z :=
    sum_nonneg fun d _ => by split; exact v.pos d; exact le_rfl
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left move pos)
    (Nat.cast_nonneg b)).trans_eq ?_
  ring

end Test

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.CheckedBound -/
section
/-! # Joint erasure and the signed correction to the comparison loss -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- Equation (14) holds with room to spare for the stated choices of
the activation and switching rates. -/
theorem check_bias {p x y : ℝ} (pmax : p ≤ 1/10)
    (xlo : 0 ≤ x) (ylo : 0 ≤ y)
    (xhi : x ≤ 4/5 + 3 * (p * (2:ℝ)^(-60:ℤ)/5) / 2) (yhi : y ≤ p) :
    1/12 ≤ 1 - x - y ∧ 1 - x - y ≤ 1 := by
  norm_num at xhi
  constructor <;> linarith

namespace Test
variable {D : Type} [Fintype D] [DecidableEq D] {n Δ b m k : ℕ} (T : Test D b n Δ)
    {p A X : ℝ} (hp : 0 < p) (small : 2*p^4 ≤ 1) (hp1 : p ≤ 1)
    (width : (b : ℝ) * p^40 = 2) (hA : 0 ≤ A) (hX : 0 ≤ X)
    (v : T.Valid (p^5) (p/2)) (arrows : T.LocalArrows) (binary : T.BinarySecond)
    (π : Rule b n) (K : ℝ) (routes : Routes (law T.base (fun d => (T.X d,T.Y d))) π K)
    (cost : K * p^2 ≤ A * X) (deficit : T.defect * p^2 ≤ A * X)
    (e : Repair.Port m (Fin k) ≃ Fin n) (U : Finset (Fin k))
    (h : T.ExactChecks (representatives e U) (p^5))
    (s t γ : Fin k → ℝ) (ax : ∀ i, meanFraction T.p (e i) = s i.2)
    (ay : ∀ i, meanFraction T.r (e i) = t i.2)
    (rate : ∀ i ∈ U, γ i = 1 - s i - t i)
    (bias : ∀ i ∈ U, 1/12 ≤ γ i ∧ γ i ≤ 1)
    (σ : Arrays b n → Fin k → PermutationTest.Perm m)
    (fix : ∀ z, Repair.Repairs (typedRule e π z) (σ z))
    (positive : (∑ z, law T.base (fun d => (T.X d,T.Y d)) z *
      (((Repair.extra U (agrees e z) (Repair.fixed (σ z))).card : ℝ) * b)) ≤ 4*K)
include hp small hp1 width hA hX v arrows binary routes cost deficit h ax ay rate bias fix positive

/-- The estimate (11) corrected by (15), after subtracting the expected
number of fresh bits. This statement concerns the joint readout before
the fresh strings are added. -/
theorem checked_bound {B : Type} [Fintype B] [DecidableEq B]
    (ρ : QIT.State (Arrays b n × (Differences b n × B)))
    (Φ : QIT.Channel (Differences b n × B) (Differences b n × Observed b n))
    (joint : (((QIT.Channel.idChannel (Arrays b n)).prod Φ).applyState ρ).matrix =
      Matrix.diagonal (fun z => (law T.w (fun t => (T.V t,T.W t,T.O t)) z : ℂ))) :
    let μ := law T.base (fun d => (T.X d,T.Y d))
    ρ.vonNeumann - ρ.marginalB.vonNeumann -
        b*p^30 * (∑ z, μ z * freshSymbols U γ (agrees e z)) ≤
      (b : ℝ) * (∑ z, μ z * T.meanLoss ((e.symm.trans (Repair.typed (σ z))).trans e)) +
      (2*Δ*p^10 + 2*p^30)*b * (∑ z, μ z * Repair.mismatches (typedRule e π z)) +
      comparisonConstant Δ A * (n + p^6 * X) + 4*Δ*n + 4*A*p^28*X -
      b*p^30/12 * (∑ z, μ z * (Repair.extra U (Repair.fixed (σ z)) (agrees e z)).card) := by
  intro μ
  have pos (z) : 0 ≤ μ z :=
    sum_nonneg fun d _ => by split; exact v.pos d; exact le_rfl
  have mov : (b:ℝ) * (∑ z, μ z * T.meanLoss (π z)) ≤
      b * (∑ z, μ z * T.meanLoss ((e.symm.trans (Repair.typed (σ z))).trans e)) +
        2*Δ*p^10*b * (∑ z, μ z * Repair.mismatches (typedRule e π z)) := by
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    have move := T.moved_loss v (π z) ((e.symm.trans (Repair.typed (σ z))).trans e)
    rw [moved_card e π z (σ z) (fix z)] at move
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left move (pos z))
      (Nat.cast_nonneg b)).trans_eq ?_
    ring
  have corr := expected_correction e U (meanFraction T.p) (meanFraction T.r)
    s t γ ax ay (fun i => (meanFraction_mem T.p v.hp.nonneg v.pp i).1)
    (fun i => (meanFraction_mem T.r v.hr.nonneg v.rr i).1)
    rate bias μ pos π σ fix K positive (p^5)
  simp only [mul_sub,sum_sub_distrib] at corr
  have falseCost := mul_le_mul_of_nonneg_left cost (show 0 ≤ 4*p^28 by positivity)
  have interference : (b:ℝ) * ((representatives e U).card * (2 * (Δ:ℝ) * (p^5)^8)) ≤
      4 * (Δ:ℝ) * n := by
    have count : ((representatives e U).card : ℝ) ≤ n := by
      exact_mod_cast (card_finset_fin_le (representatives e U))
    calc
      _ = ((representatives e U).card : ℝ) * (2 * Δ) * ((b:ℝ) * p^40) := by ring
      _ ≤ _ := by
        rw [width]
        linarith only [mul_le_mul_of_nonneg_right count (Nat.cast_nonneg (α := ℝ) Δ)]
  have main := T.component_bound v arrows binary (q_le_kappa hp small) π K routes ρ Φ joint
  have scaled := comparison_scale (n := n) (Δ := Δ) hp hp1 width hA hX cost deficit
  have total := mul_le_mul_of_nonneg_left (T.checked_loss v h π) (Nat.cast_nonneg b)
  have parts :
      (∑ z, μ z * (T.meanLoss (π z) + (p^5)^6 *
        ∑ i ∈ representatives e U, checkCost (π z) (meanFraction T.p) (meanFraction T.r) i)) =
      (∑ z, μ z * T.meanLoss (π z)) + (p^5)^6 * (∑ z, μ z *
        ∑ i ∈ representatives e U, checkCost (π z) (meanFraction T.p) (meanFraction T.r) i) := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_add,mul_left_comm (μ z) ((p^5)^6)]
  rw [parts] at total
  linarith only [main,scaled,total,interference,mov,corr,falseCost]

end Test

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.OutputBound -/
section
/-! # The comparison estimate after appending the new output words -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace Test
variable {D : Type} [Fintype D] [DecidableEq D] {n Δ b m k : ℕ} (T : Test D b n Δ)
    {p A X : ℝ} (hp : 0 < p) (small : 2*p^4 ≤ 1) (hp1 : p ≤ 1)
    (width : (b : ℝ) * p^40 = 2) (hA : 0 ≤ A) (hX : 0 ≤ X)
    (v : T.Valid (p^5) (p/2)) (arrows : T.LocalArrows) (binary : T.BinarySecond)
    (π : Rule b n) (K : ℝ) (routes : Routes (law T.base (fun d => (T.X d,T.Y d))) π K)
    (cost : K * p^2 ≤ A * X) (deficit : T.defect * p^2 ≤ A * X)
    (e : Repair.Port m (Fin k) ≃ Fin n) (U : Finset (Fin k))
    (h : T.ExactChecks (representatives e U) (p^5))
    (s t γ : Fin k → ℝ) (ax : ∀ i, meanFraction T.p (e i) = s i.2)
    (ay : ∀ i, meanFraction T.r (e i) = t i.2)
    (rate : ∀ i ∈ U, γ i = 1 - s i - t i)
    (bias : ∀ i ∈ U, 1/12 ≤ γ i ∧ γ i ≤ 1)
    (σ : Arrays b n → Fin k → PermutationTest.Perm m)
    (fix : ∀ z, Repair.Repairs (typedRule e π z) (σ z))
    (positive : (∑ z, law T.base (fun d => (T.X d,T.Y d)) z *
      (((Repair.extra U (agrees e z) (Repair.fixed (σ z))).card : ℝ) * b)) ≤ 4*K)
include hp small hp1 width hA hX v arrows binary routes cost deficit h ax ay rate bias fix positive

/-- Joint erasure and the actual entropy gain from the two output words. -/
theorem output_bound {B : Type} [Fintype B] [DecidableEq B]
    (ρ : QIT.State (Arrays b n × (Differences b n × B)))
    (Φ : QIT.Channel (Differences b n × B) (Differences b n × Observed b n))
    (joint : (((QIT.Channel.idChannel (Arrays b n)).prod Φ).applyState ρ).matrix =
      Matrix.diagonal (fun z => (law T.w (fun t => (T.V t,T.W t,T.O t)) z : ℂ)))
    (P : Noncomputability.Sampling.Nomination.Trial D n → Coins m k → ℝ) (coins : T.CoinLaw e U γ P)
    (ω : QIT.State (Strings m k b × (Differences b n × B)))
    (data : T.Appends e U P ρ.marginalB ω) :
    let μ := law T.base (fun d => (T.X d,T.Y d))
    ρ.vonNeumann - ω.vonNeumann ≤
      (b : ℝ) * (∑ z, μ z * T.meanLoss ((e.symm.trans (Repair.typed (σ z))).trans e)) +
      (2*Δ*p^10 + 2*p^30)*b * (∑ z, μ z * Repair.mismatches (typedRule e π z)) +
      comparisonConstant Δ A * (n + p^6 * X) + 4*Δ*n + 4*A*p^28*X -
      b*p^30/12 * (∑ z, μ z * (Repair.extra U (Repair.fixed (σ z)) (agrees e z)).card) := by
  have est := T.checked_bound hp small hp1 width hA hX v arrows binary π K routes cost deficit
    e U h s t γ ax ay rate bias σ fix positive ρ Φ joint
  have gain := T.fresh_gain e U γ P coins v h ρ.marginalB ω data
  rw [show (p^5)^6 = p^30 by ring] at gain
  dsimp only at est ⊢
  linarith only [gain,est]

end Test

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.MeanBroken -/
section
/-! # Averaging the cycle loss over the repaired permutations -/

namespace Noncomputability.Sampling.Pivot.Test
open Control Survival Sharing Switching Nomination Finset PermutationTest
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- The assignment may depend on the observed arrays. Each failed relation
costs at least the weight of a failed triple. -/
theorem mean_broken {m n k Δ b : ℕ} {D D₀ : Type} [Fintype D] [Fintype D₀]
    (T : Test D b n Δ) (U : Test D₀ b k Δ) {p : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1)
    (v : T.Valid (p^5) (p/2)) (u : U.Valid (p^5) (p/2))
    (R : PermutationTest.Relations (Fin k)) (cycles : R.ShortCycles)
    (H : Edges k) (types : ∀ i j, (i,j) ∈ H ↔ R.Arrow i j)
    (outdeg : ∀ i, (univ.filter fun j => (i,j) ∈ H).card ≤ Δ)
    (indeg : ∀ j, (univ.filter fun i => (i,j) ∈ H).card ≤ Δ)
    (e : Repair.Port m (Fin k) ≃ Fin n) (G : Edges n)
    (copies : ∀ i j, (e i,e j) ∈ G ↔ i.1 = j.1 ∧ (i.2,j.2) ∈ H)
    (x : T.ExactArrows G (p^5)) (y : U.ExactArrows H (p^5))
    (left : ∀ i, meanFraction T.p (e i) = meanFraction U.p i.2)
    (right : ∀ i, meanFraction T.r (e i) = meanFraction U.r i.2)
    (first : ∀ i, 4/5 ≤ meanFraction U.p i)
    (small : 80 * (Δ:ℝ) * (p^5)^2 ≤ 7)
    {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (pos : ∀ z, 0 ≤ μ z) (one : ∑ z, μ z = 1)
    (σ : Ω → Fin k → Perm m) :
    (∑ z, μ z * T.meanLoss ((e.symm.trans (Repair.typed (σ z))).trans e)) ≤
      (m+1:ℝ) * U.meanLoss 1 - (m+1:ℝ)/4 * p^30 * (∑ z, μ z * R.defect (σ z)) +
      n * (Δ:ℝ)^4 * p^40 := by
  have p₂ : p^30 ≤ ((p^5)^2)^2 := by
    rw [show ((p^5)^2)^2 = p^20 by ring]
    exact pow_le_pow_of_le_one hp.le hp1 (by decide)
  have p₃ : ((p^5)^2)^3 = p^30 := by ring
  have p₄ : ((p^5)^2)^4 = p^40 := by ring
  let a := (m+1:ℝ) * U.meanLoss 1
  let c := (m+1:ℝ)/4 * p^30
  let d := (n:ℝ) * (Δ:ℝ)^4 * p^40
  calc
    _ ≤ ∑ z, μ z * (a - c * R.defect (σ z) + d) := by
      refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (pos z)
      have bound := (T.broken_cycle U v u R cycles H types outdeg indeg e G copies x y
        left right first small (σ z)).1
      rw [p₃,p₄] at bound
      refine bound.trans (add_le_add ?_ le_rfl)
      apply sub_le_sub_left
      dsimp only [c, Relations.defect]
      rw [mul_assoc, mul_add]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right p₂ (R.D₂_nonneg (σ z))) le_rfl)
        (by positivity)
    _ = a - c * (∑ z, μ z * R.defect (σ z)) + d := by
      simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
      simp_rw [mul_left_comm (μ _) c]
      rw [← sum_mul, ← mul_sum, ← sum_mul, one, one_mul, one_mul]

end Noncomputability.Sampling.Pivot.Test
end

/- Noncomputability.WeightedRejection -/
section
/-! # Measured rejection at the replacement scale -/

namespace Noncomputability.Repair
open PermutationTest Finset

/-- The assignment and the measured bits may depend on the same outcome.
Only false positives use the adaptive matching budget. -/
theorem weighted_rejection {V Ω : Type} [DecidableEq V] [Fintype Ω] {m : ℕ}
    (T : PermutationTest) (reps : Fin T.queries → Option V)
    (R : Relations V) {g : Fin T.generators → V} (h : R.Covers T g reps)
    (μ : Ω → ℝ) (nonneg : ∀ z, 0 ≤ μ z) (one : ∑ z, μ z = 1)
    (σ : Ω → V → Perm m) (E : Ω → Port m V → Bool)
    (p : ℝ) (hp : 0 < p) (b : ℕ) (A K X : ℝ) (cost : K*p^2 ≤ A*X)
    (positive : (∑ z, μ z * (((extra (repSet T reps) (E z) (fixed (σ z))).card : ℝ) * b)) ≤
      4*K) :
    let τ := (b : ℝ) * p^31
    let U := repSet T reps
    τ * (m+1:ℝ) * (1-T.blockScore m) -
      τ * ((m+1:ℝ) * (∑ i, 17 * ((T.words i).length : ℝ)) * (∑ z, μ z * R.defect (σ z)) +
        ∑ z, μ z * ((extra U (fixed (σ z)) (E z)).card : ℝ)) - 4*A*p^29*X ≤
      τ * (m+1:ℝ) * ∑ z, μ z * rejection T reps (E z) := by
  let U := repSet T reps
  let L := ∑ i, 17 * ((T.words i).length : ℝ)
  let fp (z : Ω) := ((extra U (E z) (fixed (σ z))).card : ℝ)
  let fn (z : Ω) := ((extra U (fixed (σ z)) (E z)).card : ℝ)
  let base := (m+1:ℝ) * (1-T.blockScore m)
  let penalty := (m+1:ℝ) * L
  have point (z : Ω) :
      base - penalty * R.defect (σ z) - fn z - fp z ≤ (m+1:ℝ) * rejection T reps (E z) := by
    have raw := rejection_ge T reps R h (σ z) (E z)
    change 1 - T.blockScore m - L * R.defect (σ z) - fn z / (m+1:ℝ) - fp z / (m+1:ℝ) ≤
      rejection T reps (E z) at raw
    have size : 0 < (m+1:ℝ) := by positivity
    have scaled := mul_le_mul_of_nonneg_left raw size.le
    rw [mul_sub, mul_sub, mul_sub, mul_div_cancel₀ _ size.ne',
      mul_div_cancel₀ _ size.ne', ← mul_assoc _ L] at scaled
    exact scaled
  have avg : base - penalty * (∑ z, μ z * R.defect (σ z)) -
      (∑ z, μ z * fn z) - (∑ z, μ z * fp z) ≤
      (m+1:ℝ) * ∑ z, μ z * rejection T reps (E z) := by
    have bound := sum_le_sum (s := univ) fun z _ =>
      mul_le_mul_of_nonneg_left (point z) (nonneg z)
    simp only [mul_sub, sum_sub_distrib, mul_left_comm (μ _) penalty,
      mul_left_comm (μ _) (m+1:ℝ), ← sum_mul, ← mul_sum, one, one_mul] at bound
    exact bound
  have fp_cost : (∑ z, μ z * fp z) * b ≤ 4*K := by
    rw [sum_mul]
    simpa only [mul_assoc, fp, U] using positive
  have charge : (b : ℝ) * p^31 * (∑ z, μ z * fp z) ≤ 4*A*p^29*X := by
    calc
      _ = ((∑ z, μ z * fp z) * b) * p^31 := by ring
      _ ≤ 4*K * p^31 := mul_le_mul_of_nonneg_right fp_cost (pow_nonneg hp.le _)
      _ = (4*p^29) * (K*p^2) := by ring
      _ ≤ (4*p^29) * (A*X) := mul_le_mul_of_nonneg_left cost (by positivity)
      _ = _ := by ring
  have weighted := mul_le_mul_of_nonneg_left avg (show 0 ≤ (b:ℝ) * p^31 by positivity)
  dsimp only [base, penalty, L, fn, fp, U] at weighted charge ⊢
  linarith only [weighted,charge]

end Noncomputability.Repair
end

/- Noncomputability.RejectionBranch -/
section
/-! # Entropy change for a fixed set of replacement sites -/

namespace Noncomputability.Sampling
open Sharing Finset

/-- For a fixed replacement flag, the unobserved rejection set costs at
most one bit per site. The old outputs cost at most their log dimension
in either direction, even with a quantum residual system. -/
theorem rejection_branch {I D B : Type} [Fintype I] [DecidableEq I]
    [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]
    (W : ℕ) (ρ : QIT.State ((I → D) × B)) (E : QIT.Ensemble (Finset I) B)
    (ω : QIT.State ((I → Word W) × B)) (before : E.averageState = ρ.marginalB)
    (after : ω.matrix = ∑ S, (E.probs S : ℝ) • ((freshWords S W).prod (E.states S)).matrix) :
    |ω.vonNeumann - ρ.vonNeumann - (W:ℝ) * ∑ S, (E.probs S : ℝ) * S.card| ≤
      (Fintype.card I : ℝ) * (1 + QIT.log2 (Fintype.card D)) := by
  have fresh : (∑ S, (E.probs S : ℝ) * (freshWords S W).vonNeumann) =
      (W : ℝ) * ∑ S, (E.probs S : ℝ) * S.card := by
    rw [mul_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [fresh_words_entropy]
    ring
  have lower := fresh_ensemble E (fun S => freshWords S W) ω after
  rw [fresh, before] at lower
  let L : QIT.Ensemble (Finset I) ((I → Word W) × B) :=
    ⟨E.probs, E.weights_sum, fun S => (freshWords S W).prod (E.states S)⟩
  have avg : L.averageState = ω := by
    apply QIT.State.ext
    exact after.symm
  have labels : QIT.log2 (Fintype.card (Finset I)) = (Fintype.card I : ℝ) := by
    rw [Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat, QIT.log2,
      Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  have upper := QIT.Ensemble.holevo_le_log_card_input L
  change L.averageState.vonNeumann -
    (∑ S, (E.probs S : ℝ) * ((freshWords S W).prod (E.states S)).vonNeumann) ≤
      QIT.log2 (Fintype.card (Finset I)) at upper
  rw [avg, labels] at upper
  simp only [QIT.State.vonNeumann_prod, mul_add, sum_add_distrib] at upper
  rw [fresh] at upper
  have residual := QIT.Ensemble.vonNeumann_average_ge_sum E
  rw [before] at residual
  have size : QIT.log2 (Fintype.card (I → D)) =
      (Fintype.card I : ℝ) * QIT.log2 (Fintype.card D) := by
    rw [Fintype.card_fun, Nat.cast_pow, QIT.log2, QIT.log2, Real.log_pow, mul_div_assoc]
  have oldHi := QIT.State.conditionalEntropy_le_log_card_left ρ
  have oldLo := QIT.State.conditionalEntropy_neg_log_card_left_le ρ
  rw [QIT.State.conditionalEntropy_eq, size] at oldHi oldLo
  rw [abs_le, mul_add (Fintype.card I : ℝ), mul_one]
  constructor
  · linarith only [lower, oldHi, Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
  · linarith only [upper, residual, oldLo]

end Noncomputability.Sampling
end

/- Noncomputability.ReplacementFlags -/
section
/-! # Marginal replacement probability and entropy of the public flags -/

namespace Noncomputability.Sampling
open Finset

/-- Independent replacement flags cost one binary entropy per site,
including at the two deterministic endpoints of the bias interval. -/
theorem replacement_flags (n : ℕ) (ξ : ℝ) (lo : 0 ≤ ξ) (hi : ξ ≤ 1)
    (p : (Fin n → Bool) → ℝ)
    (law : ∀ w, p w = ∏ i, if w i = true then ξ else 1 - ξ) :
    (∀ i : Fin n, (∑ w : Fin n → Bool, if w i = true then p w else 0) = ξ) ∧
    -(∑ w, QIT.xlog2 (p w)) = n * (-(QIT.xlog2 ξ + QIT.xlog2 (1-ξ))) := by
  let r (b : Bool) := if b = true then ξ else 1 - ξ
  have one : ∑ b, r b = 1 := by
    rw [Fintype.sum_bool]
    change ξ + (1 - ξ) = 1
    rw [add_comm, sub_add_cancel]
  have coordinate (i : Fin n) (g : Bool → ℝ) :
      (∑ w, p w * g (w i)) = ξ * g true + (1-ξ) * g false := by
    simpa [law, Fintype.sum_bool, r] using
      product_coordinate (fun _ : Fin n => r) (fun _ => one) i g
  constructor
  · intro i
    simpa [mul_ite] using coordinate i (fun b => if b = true then (1:ℝ) else 0)
  have split_log (w : Fin n → Bool) :
      QIT.xlog2 (p w) = ∑ i, p w * QIT.log2 (r (w i)) := by
    rw [QIT.xlog2_eq_mul_log2, ← mul_sum]
    have mass : p w = ∏ i, r (w i) := law w
    have nn : 0 ≤ p w := by
      rw [mass]
      exact prod_nonneg fun i _ => ite_nonneg lo (sub_nonneg.mpr hi)
    rcases nn.eq_or_lt with zero | pos
    · simp only [← zero, zero_mul]
    have nz : ∀ i ∈ univ, r (w i) ≠ 0 := fun i hi' he =>
      pos.ne' (mass.trans (prod_eq_zero hi' he))
    simp only [QIT.log2, mass, Real.log_prod nz, sum_div]
  have single (i : Fin n) :
      (∑ w, p w * QIT.log2 (r (w i))) = QIT.xlog2 ξ + QIT.xlog2 (1-ξ) := by
    simpa [QIT.xlog2_eq_mul_log2, r] using coordinate i (fun b => QIT.log2 (r b))
  simp_rw [split_log]
  rw [sum_comm]
  simp_rw [single]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg]

end Noncomputability.Sampling
end


