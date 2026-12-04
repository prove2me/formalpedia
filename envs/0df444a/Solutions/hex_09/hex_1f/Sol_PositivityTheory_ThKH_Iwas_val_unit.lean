-- Prove2me | solution 1 for PositivityTheory.ThKH.Iwas.val_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:16:25.090429+00:00
-- url     : https://prove2.me/submissions/465802e1-c2da-406d-b4ea-bcc5d51d850e

import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InertDef
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_b8.hex_71.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasFrame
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
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Iwas
open scoped Matrix TensorProduct nonZeroDivisors
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {v : Pl F} {w : HeightOneSpectrum (𝓞 E)}
omit [NumberField F]
namespace PositivityTheory.ThKH.Iwas
theorem _root_.solution (h : w.under (𝓞 F) = v) {s : 𝓞 F} (hs : s ∉ v.asIdeal) : w.valuation E (algebraMap F E s) = 1 := by
  subst h
  exact (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := E) w (r := algebraMap (𝓞 F) (𝓞 E) s)).2 hs
end PositivityTheory.ThKH.Iwas
