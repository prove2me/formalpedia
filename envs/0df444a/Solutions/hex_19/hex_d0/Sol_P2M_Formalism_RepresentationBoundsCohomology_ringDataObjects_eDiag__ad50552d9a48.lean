-- Prove2me | solution 1 for P2M_Formalism_RepresentationBoundsCohomology_ringDataObjects_eDiag__ad50552d9a48
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:10:46.354474+00:00
-- url     : https://prove2.me/submissions/3d683663-2ed0-4d11-9351-d5ddd8d649b3

import Definitions.hex_65.hex_f7.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_FinrankRangeEq
import Definitions.hex_02.hex_7d.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_RingObjectsOfMatrixData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.ringDataObjects
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities
namespace Formalism.RepresentationBoundsCohomology.ringDataObjects
theorem _root_.solution (A : Type) [CommRing A] (d : Type) [Fintype d] [DecidableEq d] (S : d → Prop)
    [DecidablePred S] (β : d → A) (t : ℕ) (α : ℕ → A) :
    (Matrix.diagonal fun a => if S a then (1 : A) else 0) * ((List.range t).tail.map fun i =>
      (Matrix.diagonal fun a => if S a then β a else 0) -
        α i • (Matrix.diagonal fun a => if S a then (1 : A) else 0)).prod =
      Matrix.diagonal fun a => if S a then ∏ i ∈ Finset.Ioo 0 t, (β a - α i) else 0 := by
  have hc : ∀ f g : d → A, Matrix.diagonal f * Matrix.diagonal g =
      Matrix.diagonal g * Matrix.diagonal f := by
    intro f g
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext a
    exact mul_comm _ _
  have hf : ∀ i, (Matrix.diagonal fun a => if S a then β a else 0) -
      α i • (Matrix.diagonal fun a => if S a then (1 : A) else 0) =
      Matrix.diagonal fun a => if S a then β a - α i else 0 := by
    intro i
    ext a b
    by_cases hab : a = b
    · subst hab
      by_cases hs : S a <;> simp [hs]
    · simp [Matrix.diagonal_apply, hab]
  have hp : ∀ l : List ℕ, (Matrix.diagonal fun a => if S a then (1 : A) else 0) *
      (l.map fun i => Matrix.diagonal fun a => if S a then β a - α i else 0).prod =
      Matrix.diagonal fun a => if S a then (l.map fun i => β a - α i).prod else 0 := by
    intro l
    induction l with
    | nil => simp only [List.map_nil, List.prod_nil, mul_one]
    | cons x l ih =>
      rw [List.map_cons, List.prod_cons, ← mul_assoc, hc, mul_assoc, ih,
        Matrix.diagonal_mul_diagonal]
      congr 1
      funext a
      by_cases hs : S a <;> simp [hs]
  have hl : ∀ f : ℕ → A, ((List.range t).tail.map f).prod = ∏ i ∈ Finset.Ioo 0 t, f i := by
    intro f
    have hnd : (List.range t).tail.Nodup :=
      List.Nodup.sublist (List.tail_sublist _) (List.nodup_range ..)
    rw [← List.prod_toFinset f hnd]
    congr 1
    ext x
    rw [List.mem_toFinset, Finset.mem_Ioo]
    cases t with
    | zero => simp
    | succ n =>
      rw [List.range_succ_eq_map, List.tail_cons, List.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [List.mem_range] at hy
        omega
      · intro h
        exact ⟨x - 1, List.mem_range.2 (by omega), by omega⟩
  simp only [hf]
  rw [hp]
  congr 1
  funext a
  simp only [hl]
end Formalism.RepresentationBoundsCohomology.ringDataObjects
