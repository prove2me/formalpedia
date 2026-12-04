-- Prove2me | solution 1 for GlobalTheory.CharVal.ordDet_vpLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:57:31.15875+00:00
-- url     : https://prove2.me/submissions/cc84910b-be6f-432b-9b87-a45c87525c3f

import Mathlib
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_f9.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSupportedIdele
import Definitions.hex_2b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPowLocKMulInf
import Definitions.hex_1b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RingHomEqOfComapEqUnramifiedDegreeOne
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StarDetMulDetMem
import Definitions.hex_67.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVDetLat
import Definitions.hex_f6.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormSpanInvol
import Definitions.hex_da.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPowPrincipal
import Definitions.hex_d3.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocCharEqZpowMul
import Definitions.hex_5c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SpanImageLeOf
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjPConjP
import Definitions.hex_a2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsComapPrime
import Definitions.hex_61.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CharacterValueAtT
import Theorems.hex_87.hex_73.Thm_GlobalTheory_CharVal_ordDet_eq
import Theorems.hex_63.hex_57.Thm_GlobalTheory_CharVal_MaxV_mem_locP
import Theorems.hex_3d.hex_ef.Thm_GlobalTheory_CharVal_Vp_vp_main
import Theorems.hex_24.hex_23.Thm_GlobalTheory_CharVal_intAt_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain WithZero
noncomputable section
open GlobalTheory GlobalTheory.CharVal
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace GlobalTheory.CharVal
theorem _root_.solution {P Q : HeightOneSpectrum (𝓞 E)} (hP : P ≠ conjPrime₂ P) {m : ℤ} (h : MaxV Q (vpIdeal P) (exp (-m))) :
    ordDet Q (vpLat P) = m := by
  obtain ⟨-, -, -, -, e⟩ := GlobalTheory.CharVal.Vp.vp_main E P hP
  refine ordDet_eq ?_ (e ▸ h)
  obtain ⟨a, -, ha⟩ := h.2
  have ha0 : a ≠ 0 := by rintro rfl; rw [map_zero] at ha; exact exp_ne_zero ha.symm
  refine ⟨LinearEquiv.smulOfNeZero E (Sp E 1) a ha0, fun x => ?_⟩
  have e1 : LinearEquiv.smulOfNeZero E (Sp E 1) a ha0 x ∈ localization₂ Q.asIdeal (vpLat P) ↔ a * x 0 ∈ localization₂ Q.asIdeal (vpIdeal P) :=
    Iff.rfl
  rw [e1, h.mem_locP exp_ne_zero, stdAt, mem_localization_standardLattice, Fin.forall_fin_one, intAt_iff, map_mul, ha,
    mul_le_iff_le_one_right (zero_lt_iff.2 exp_ne_zero)]
end GlobalTheory.CharVal
