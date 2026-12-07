-- Prove2me | solution 1 for GlobalTheory.HeckeSplitAll.Fin.exists_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T21:45:48.266766+00:00
-- url     : https://prove2.me/submissions/6e970bab-8a03-4d95-8360-fbee003b9f6b

import Mathlib
import Definitions.hex_e4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLoc
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_e2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinPartOneMulInvMemHeckeSplitCongruence
import Theorems.hex_84.hex_b3.Thm_GlobalTheory_HeckeSplitAll_Fin_val_int_le
import Theorems.hex_fe.hex_8d.Thm_GlobalTheory_HeckeSplitAll_Fin_val_nat_le
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c1.hex_5e.Thm_GlobalTheory_AdLat_strong_approximation_mod_nat
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.HeckeSplitAll GlobalTheory.HeckeSplitAll.Fin
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.HeckeSplitAll.Fin
theorem _root_.solution (s : FiniteAdeleRing (𝓞 E) E) :
    ∃ m : ℕ, 0 < m ∧ ∀ Q : HeightOneSpectrum (𝓞 E), Valued.v ((m : Q.adicCompletion E) * s Q) ≤ 1 := by
  obtain ⟨x, a, ha, rfl⟩ := (GlobalTheory.AdLat.strong_approximation_mod_nat E 1 one_pos).1 s
  obtain ⟨m, hm, hi⟩ := exists_integral_multiples ℤ ℚ (L := E) {x}
  have hi := hi x (Finset.mem_singleton_self x)
  refine ⟨m.natAbs, Int.natAbs_pos.2 hm, fun Q => ?_⟩
  have h1 : IsIntegral ℤ ((m.natAbs : E) * x) := by
    rcases Int.natAbs_eq m with h | h
    · rw [h, zsmul_eq_mul, Int.cast_natCast] at hi; exact hi
    · rw [h, neg_smul, zsmul_eq_mul, Int.cast_natCast] at hi; exact neg_neg ((m.natAbs : E) * x) ▸ hi.neg
  obtain ⟨r, hr⟩ : ∃ r : 𝓞 E, (r : E) = (m.natAbs : E) * x := ⟨⟨_, h1⟩, rfl⟩
  have e : (m.natAbs : Q.adicCompletion E) * (algebraMap E (FiniteAdeleRing (𝓞 E) E) x + 1 • a) Q =
      algebraMap E (Q.adicCompletion E) (r : E) + (m.natAbs : Q.adicCompletion E) * a Q := by
    rw [one_smul, hr]
    change _ * (algebraMap E (Q.adicCompletion E) x + a Q) = algebraMap E (Q.adicCompletion E) ((m.natAbs : E) * x) + _
    rw [map_mul, map_natCast, mul_add]
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · exact val_int_le Q r
  · rw [Valuation.map_mul]; exact mul_le_one' (val_nat_le Q _) (ha Q)
end GlobalTheory.HeckeSplitAll.Fin
