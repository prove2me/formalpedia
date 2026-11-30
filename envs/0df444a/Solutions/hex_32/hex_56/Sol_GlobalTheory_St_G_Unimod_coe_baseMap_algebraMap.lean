-- Prove2me | solution 1 for GlobalTheory.St.G.Unimod.coe_baseMap_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:20:22.692044+00:00
-- url     : https://prove2.me/submissions/3de4560a-a66a-4e6e-8ec1-c6ce58acd5c1

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_5b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsEqTransposeMulMapOfIdempotent
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_e6.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsPrincipalIdealRingSemiLoc
import Definitions.hex_da.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLocalUnitaryOfSelfDualAtPlace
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
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.Unimod
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
namespace GlobalTheory.St.G.Unimod
theorem _root_.solution (s : 𝓞 F) :
    (baseMap E v (algebraMap (𝓞 F) _ s) : E ⊗[F] v.adicCompletion F) =
      inclE (F := F) (v.adicCompletion F) (algebraMap F E (s : F)) := by
  change (1 : E) ⊗ₜ[F] (algebraMap F (v.adicCompletion F) (s : F)) = algebraMap F E (s : F) ⊗ₜ[F] 1
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
end GlobalTheory.St.G.Unimod
