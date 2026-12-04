-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcVal.VolV.absV_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:29:54.514945+00:00
-- url     : https://prove2.me/submissions/35947824-7334-49e6-abfc-10377a35560a

import Mathlib
import Definitions.hex_ee.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_MemALImage
import Definitions.hex_29.hex_09.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_AbsVDetBigL
import Theorems.hex_d4.hex_08.Thm_Formalism_HermitianLattices_Ext_L3_Cell_InI_zero
import Theorems.hex_ee.hex_4d.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_zero
import Theorems.hex_79.hex_4a.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_zero
import Theorems.hex_05.hex_80.Thm_Formalism_L2_SG_Pf_NcVal_VolOrdW_absV_mul
import Theorems.hex_4b.hex_02.Thm_Formalism_L2_SG_Pf_NcVal_VolOrdW_absV_one
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_d8.hex_b1.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_absV_mul
import Theorems.hex_93.hex_4c.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_absV_one
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.Pf.NcVal.VolV
open Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.LocVol Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory NumberField IsDedekindDomain
open scoped ENNReal TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.L2.SG.Pf.NcVal.VolV
theorem _root_.solution (x : Fv F v) (n : ℕ) : absV v (x ^ n) = absV v x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, VolOrdW.absV_one]
  | succ n ih => rw [pow_succ, VolOrdW.absV_mul, ih, pow_succ]
end Formalism.L2.SG.Pf.NcVal.VolV
