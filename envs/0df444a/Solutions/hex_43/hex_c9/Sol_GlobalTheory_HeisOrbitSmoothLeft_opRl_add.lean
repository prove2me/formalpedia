-- Prove2me | solution 1 for GlobalTheory.HeisOrbitSmoothLeft.opRl_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:46:28.441952+00:00
-- url     : https://prove2.me/submissions/9f49cb05-08f8-4a54-a185-957ee62dfecb

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_85.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaSubSelf
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_57.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DOpDef
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffOfContinuousOneParameter
import Definitions.hex_84.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergOrbitCoefficientSmooth
import Definitions.hex_44.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ArchimedeanDarbouxCoordsOneParamOrbitSmooth
import Theorems.hex_e4.hex_11.Thm_GlobalTheory_HeisOrbitSmoothLeft_at_mul_left
import Theorems.hex_16.hex_e5.Thm_GlobalTheory_HeisOrbitSmoothLeft_mat_mul_left
import Theorems.hex_f2.hex_6a.Thm_GlobalTheory_HeisOrbitSmoothLeft_opLl_apply
import Theorems.hex_e8.hex_bc.Thm_GlobalTheory_HeisOrbitSmoothLeft_opLl_archCo
import Theorems.hex_da.hex_b5.Thm_GlobalTheory_HeisOrbitSmoothLeft_opRl_apply
import Theorems.hex_6d.hex_98.Thm_GlobalTheory_HeisOrbitSmooth_at_lift
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix
open scoped Classical
open GlobalTheory.HeisOrbit GlobalTheory.HeisOrbitSmooth
noncomputable section
open GlobalTheory GlobalTheory.HeisOrbitSmoothLeft
open scoped ContDiff
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
local notation "Vs" κ => (κ → mixedEmbedding.mixedSpace F) × (κ → mixedEmbedding.mixedSpace F)
namespace GlobalTheory.HeisOrbitSmoothLeft
theorem _root_.solution (M : Model σ X W) (γ : Multiplicative ℝ →* UA σ X.J) (s t : ℝ) :
    opRl M γ (s + t) = opRl M γ s * opRl M γ t := by
  refine ContinuousLinearMap.ext fun w => ?_
  rw [ContinuousLinearMap.mul_apply, opRl_apply, opRl_apply, opRl_apply,
    opLl_apply M (mat (γ (Multiplicative.ofAdd t))) w,
    opLl_archCo M _ (at_mul_left (at_lift M.co w) _),
    opLl_apply, ofAdd_add, map_mul, mat_mul_left, Matrix.mul_assoc]
end GlobalTheory.HeisOrbitSmoothLeft
