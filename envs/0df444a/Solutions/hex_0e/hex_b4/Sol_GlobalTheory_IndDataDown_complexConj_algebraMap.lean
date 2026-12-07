-- Prove2me | solution 1 for GlobalTheory.IndDataDown.complexConj_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:41:17.834207+00:00
-- url     : https://prove2.me/submissions/da7f800d-f46a-492c-b84f-0a75dc2f2d25

import Mathlib
import Definitions.hex_f1.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsOrbitProd
import Definitions.hex_19.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormVLeOfFix
import Definitions.hex_a1.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAbelianTotallyRealExtPrescribedCompletionStatement
import Definitions.hex_df.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCmFieldLiftDisjointOfRealSolvableStatement
import Definitions.hex_6c.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexConjAlgebraMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.CuspRep GlobalTheory.FunExt
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.IndDataDown
namespace GlobalTheory.IndDataDown
theorem _root_.solution (K K' : Type) [Field K] [NumberField K] [IsCMField K] [Field K'] [NumberField K']
    [IsCMField K'] [Algebra K K'] (t : K) :
    IsCMField.complexConj K' (algebraMap K K' t) = algebraMap K K' (IsCMField.complexConj K t) := by
  let φ : K' →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  apply φ.injective
  rw [IsCMField.complexEmbedding_complexConj, ← RingHom.comp_apply φ (algebraMap K K'),
    ← IsCMField.complexEmbedding_complexConj K (φ.comp (algebraMap K K')) t]
  rfl
end GlobalTheory.IndDataDown
