-- Prove2me | solution 1 for PositivityTheory.ThKH.Iwas.mul_sg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:46:41.856562+00:00
-- url     : https://prove2.me/submissions/eb8a5465-c19f-4928-98e1-5445e9ba6c9c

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
namespace PositivityTheory.ThKH.Iwas
theorem _root_.solution (u : AF F) (a : Fv F v) : u * sg v a = sg v (evFin F v u * a) := by
  refine Prod.ext (mul_zero _) (af_ext fun t => ?_)
  change Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV F t (u.2 * singleFin v a) = Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV F t (singleFin v _)
  by_cases ht : t = v
  · subst ht
    rw [map_mul, evalV_singleFin_self, evalV_singleFin_self]; rfl
  · rw [map_mul, evalV_singleFin_ne ht, evalV_singleFin_ne ht, mul_zero]
end PositivityTheory.ThKH.Iwas
