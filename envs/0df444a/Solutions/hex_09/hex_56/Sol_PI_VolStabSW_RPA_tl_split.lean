-- Prove2me | solution 1 for PI.VolStabSW.RPA.tl_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:44:09.284823+00:00
-- url     : https://prove2.me/submissions/a16f90ff-6972-481a-8f91-3eefe3bc5b20

import Mathlib
import Definitions.hex_76.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_RestrProdSt
import Definitions.hex_c8.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_ESSymmApply
import Theorems.hex_61.hex_40.Thm_PI_VolStabSW_RPA_hasProd_ind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW PI.VolStabSW.RPA
open MeasureTheory Filter Finset
open scoped NNReal ENNReal
variable {ι : Type} {W : ι → Type} [∀ i, MeasurableSpace (W i)]
variable (m : ∀ i, Measure (W i)) (L : ∀ i, Set (W i))
variable {m L}
namespace PI.VolStabSW.RPA
theorem _root_.solution [DecidableEq ι] (hT : TailH m L) {S T : Finset ι} (h : S ⊆ T) :
    tl m L S = (∏ i ∈ T \ S, am m L i) * tl m L T := by

  have h1 := hasProd_ind hT S
  have h2 := hasProd_ind hT T
  have h3 : HasProd ((↑(T \ S) : Set ι).mulIndicator (am m L)) (∏ i ∈ T \ S, am m L i) := by
    have : HasProd ((↑(T \ S) : Set ι).mulIndicator (am m L))
        (∏ b ∈ T \ S, (↑(T \ S) : Set ι).mulIndicator (am m L) b) :=
      hasProd_prod_of_ne_finset_one (s := T \ S) (f := (↑(T \ S) : Set ι).mulIndicator (am m L))
      (fun b hb => by rw [Set.mulIndicator_apply, if_neg (by simpa using hb)])
    rwa [Finset.prod_congr rfl (fun b hb => by rw [Set.mulIndicator_apply, if_pos (by simpa using hb)])] at this
  have h4 := h3.mul h2
  have e : ({i | i ∉ S} : Set ι).mulIndicator (am m L) =
      (↑(T \ S) : Set ι).mulIndicator (am m L) * ({i | i ∉ T} : Set ι).mulIndicator (am m L) := by
    funext i
    simp only [Pi.mul_apply, Set.mulIndicator_apply, Set.mem_setOf_eq, Finset.coe_sdiff, Set.mem_diff,
      Finset.mem_coe]
    by_cases hT' : i ∈ T <;> by_cases hS : i ∈ S <;> simp [hT', hS] <;> exact absurd (h hS) hT'
  rw [e] at h1
  exact h1.unique h4
end PI.VolStabSW.RPA
