-- Prove2me | solution 1 for PositivityTheory.ThKH.Iwas.at_mulVec_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:14:40.724523+00:00
-- url     : https://prove2.me/submissions/33d37d62-60b6-4167-982d-08c83fbdbe3d

import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InertDef
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_cd.hex_fb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasAd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Iwas
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG PositivityTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {v : Pl F} {w : HeightOneSpectrum (𝓞 E)}
variable {ι κ μ : Type}
omit [NumberField E]
namespace PositivityTheory.ThKH.Iwas
theorem _root_.solution [Fintype κ] (M : Matrix ι κ (AE F E)) {y : κ → AE F E} (hy : At (evFin F v) y) :
    At (evFin F v) (M *ᵥ y) := fun u hu => by rw [← Matrix.mulVec_smul, hy u hu, Matrix.mulVec_zero]
end PositivityTheory.ThKH.Iwas
