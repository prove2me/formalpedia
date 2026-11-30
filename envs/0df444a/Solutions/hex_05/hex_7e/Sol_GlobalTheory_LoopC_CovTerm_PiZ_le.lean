-- Prove2me | solution 1 for GlobalTheory.LoopC.CovTerm.PiZ_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:13:52.029234+00:00
-- url     : https://prove2.me/submissions/14937f3f-f6c7-426b-b850-63c026d34331

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_40.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeCongruenceStabiliser
import Definitions.hex_a3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoveringOHolds
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_81.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CongruenceStabUFromIntegralUnipotentIsometryStatement
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeIntegralUnipotentStabilizerOfTerm
import Theorems.hex_68.hex_54.Thm_GlobalTheory_LoopC_CovTerm_frameExp_le
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_6d.hex_d8.Thm_GlobalTheory_LoopV_Cover_Deep_trans
import Theorems.hex_46.hex_8d.Thm_GlobalTheory_SA_IsComp_congr
import Theorems.hex_ba.hex_e1.Thm_GlobalTheory_SA_IsPairMap_congr
import Theorems.hex_bc.hex_49.Thm_GlobalTheory_SA_IsSig_congr
import Theorems.hex_78.hex_ef.Thm_GlobalTheory_real_places_facts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.CovTerm
namespace GlobalTheory.LoopC.CovTerm
theorem _root_.solution (D : D7) (b : ℝ) (n : ℕ) (hb : 1 ≤ b) (hrd : D.host.rdE ≤ b) (Z : GramM D) :
    PiZ (embS D) Z ≤ (b ^ ((2 + 4 * n) * (D.R.rS + 1) ^ 2)) ^ ((D.R.rS + 1) * D.R.f) * sizeZ D b n Z := by
  obtain ⟨hc, -, -, hm, h1, -⟩ := GlobalTheory.real_places_facts D
  unfold PiZ sizeZ
  rw [← hc, pow_mul _ (D.R.rS + 1), ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun v _ => Finset.prod_nonneg fun _ _ => by positivity) fun v _ => ?_
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  nth_rewrite 4 [← Finset.card_range (D.R.rS + 1)]
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun _ _ => by positivity) fun l hl => ?_
  have hl' : l + 1 ≤ D.R.rS + 1 := Finset.mem_range.1 hl
  have e : b ^ ((n : ℝ) * (D.R.m : ℝ) ^ 2) = b ^ (4 * n * (D.R.rS + 1) ^ 2) := by
    rw [← Real.rpow_natCast b (4 * n * (D.R.rS + 1) ^ 2), hm]; congr 1; push_cast; ring
  rw [e, add_comm 1 l]
  refine max_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb) (le_max_left _ _)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  unfold absDl absReal
  have e2 : D.host.rdE ^ (-(2 * (frameExp D.R.rS (l + 1) : ℝ))) =
      (D.host.rdE ^ (2 * frameExp D.R.rS (l + 1)))⁻¹ := by
    rw [Real.rpow_neg (by linarith), ← Real.rpow_natCast]; congr 2; push_cast; rfl
  have h3 : D.host.rdE ^ (2 * frameExp D.R.rS (l + 1)) ≤ b ^ (2 * (D.R.rS + 1) ^ 2) :=
    (pow_le_pow_left₀ (by linarith) hrd _).trans
      (pow_le_pow_right₀ hb (Nat.mul_le_mul_left _ (frameExp_le _ _ hl')))
  rw [e2, add_mul, pow_add]
  have h4 : 0 < D.host.rdE ^ (2 * frameExp D.R.rS (l + 1)) := by positivity
  have h5 : 0 < b ^ (4 * n * (D.R.rS + 1) ^ 2) := by positivity
  calc _ = D.host.rdE ^ (2 * frameExp D.R.rS (l + 1)) * b ^ (4 * n * (D.R.rS + 1) ^ 2) *
        (‖embS D v (leadMinorE Z (l + 1))‖ * (D.host.rdE ^ (2 * frameExp D.R.rS (l + 1)))⁻¹ /
          b ^ (4 * n * (D.R.rS + 1) ^ 2)) := by field_simp
    _ ≤ _ := by gcongr
end GlobalTheory.LoopC.CovTerm
