-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcVal.OmVSt.OmX.trV_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:09:23.332071+00:00
-- url     : https://prove2.me/submissions/7a6e5f0e-6c0f-42d8-afe7-807a975f5ac6

import Mathlib
import Definitions.hex_83.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_HRSmulERight
import Definitions.hex_70.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OneMemOev
import Theorems.hex_7e.hex_83.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmX_trV_tmul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.Pf.NcVal.OmVSt Formalism.L2.SG.Pf.NcVal.OmVSt.OmX
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  NumberField IsDedekindDomain Formalism.L2.SG.Pf.NcVal.OmVSt.OmW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.L2.SG.Pf.NcVal.OmVSt.OmX
theorem _root_.solution (c : Fv F v) :
    trV v (algebraMap (Fv F v) (Fv F v ⊗[F] E) c) = algebraMap F (Fv F v) (Module.finrank F E : F) * c := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, trV_tmul,
    ← map_one (algebraMap F E), Algebra.trace_algebraMap, nsmul_eq_mul, mul_one, Algebra.smul_def]
end Formalism.L2.SG.Pf.NcVal.OmVSt.OmX
