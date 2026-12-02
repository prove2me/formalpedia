-- Prove2me | solution 1 for GlobalTheory.GaugeEx.GramDensity.continuousOn_wt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:33:38.409449+00:00
-- url     : https://prove2.me/submissions/1765fdac-f542-4c89-a221-27ec92de55a5

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_94.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LrActScalar
import Definitions.hex_34.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetConsColNeZero
import Definitions.hex_4e.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HformMulVecRight
import Definitions.hex_4b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreFamilyHermitianQuadraticFormAtUnitProps
import Definitions.hex_88.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreMeasureInvariantSupportedOrbitNeZeroStatement
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemen
import Definitions.hex_7c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoStepPairMeasureFiniteOnCompacts
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_08.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorNiceRingArtinianReducedOpenUnits
import Definitions.hex_4a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapPairsContinuousDensityNearDiagonal
import Theorems.hex_e2.hex_ff.Thm_GlobalTheory_GaugeEx_GramDensity_continuous_alg
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_b8.hex_6d.Thm_GlobalTheory_GaugeEx_modu_basic
import Theorems.hex_fd.hex_2f.Thm_GlobalTheory_GaugeEx_nice_tensor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.GramDensity
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
  (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
  [LocallyCompactSpace R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R]
namespace GlobalTheory.GaugeEx.GramDensity
theorem _root_.solution (h : Nice R) (M : ℕ) : ContinuousOn (wt F E R M) {r | IsUnit r} := by
  have h1 := (modu_basic (R ⊗[F] E)).2.2.2 (nice_tensor F E R h).2.2
  have h2 := (modu_basic R).2.2.2 h.2.2.1
  have h3 := continuous_alg (F := F) (E := E) R
  unfold wt
  refine ContinuousOn.mul (h1.comp (h3.pow M).continuousOn fun r hr => (IsUnit.map _ hr).pow M)
    (ContinuousOn.inv₀ (h2.comp (continuous_id.mul continuous_id).continuousOn
      fun r hr => IsUnit.mul hr hr) fun r hr => ((modu_basic R).1 _ (IsUnit.mul hr hr)).1.ne')
end GlobalTheory.GaugeEx.GramDensity
