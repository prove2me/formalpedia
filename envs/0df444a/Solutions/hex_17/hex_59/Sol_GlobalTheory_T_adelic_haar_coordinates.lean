-- Prove2me | solution 1 for GlobalTheory.T.adelic_haar_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:52:28.950484+00:00
-- url     : https://prove2.me/submissions/ab100487-60ac-4bfb-a6bb-1efc86f7b85e

import Mathlib
import Definitions.hex_0b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHaarCoordinates
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_70.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AveragedIntegralFunctional
import Definitions.hex_23.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHaarCoordinatesStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_9d.hex_2c.Thm_GlobalTheory_HaarCoord_haar_coord_transfer
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (ι : Type) [Fintype ι] (b : Module.Basis ι F E) (d : ℕ)
    (μ : @Measure (Fin d → AE F E) (borel _)), @Measure.IsAddHaarMeasure _ _ _ (borel _) μ →
    ∃ ν : @Measure (Fin d × ι → AF F) (borel _), @Measure.IsAddHaarMeasure _ _ _ (borel _) ν ∧
      ∀ g : (Fin d × ι → AF F) → ℂ,
        (Integrable g ν → Integrable (fun u : Fin d → AE F E => g (fun p => (Algebra.TensorProduct.basis (AF F) b).repr (u p.1) p.2)) μ) ∧
        ∫ u, g (fun p => (Algebra.TensorProduct.basis (AF F) b).repr (u p.1) p.2) ∂μ = ∫ t, g t ∂ν := by
  first | exact @GlobalTheory.HaarCoord.haar_coord_transfer | exact GlobalTheory.HaarCoord.haar_coord_transfer | (intros; apply GlobalTheory.HaarCoord.haar_coord_transfer <;> assumption)
end _root_.GlobalTheory.T
