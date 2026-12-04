-- Prove2me | solution 1 for GlobalTheory.FrameIsoReal.frameEquiv_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:40:27.704485+00:00
-- url     : https://prove2.me/submissions/e31387aa-b45f-450a-838a-f1ff31329d25

import Mathlib
import Definitions.hex_0f.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SingularValueFrame
import Definitions.hex_88.hex_53.Def_Formalism_LocalRingCardinality_SpanPowerMembership_SignSplitEquivInl
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignFrameUnitaryIso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
noncomputable section
open GlobalTheory GlobalTheory.FrameIsoReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {w : InfinitePlace F}
variable (σ J) (h : IsCMExt F E σ) (τ : EmbOver E w) (ε : Fin n → Bool) (b : GL (Fin n) (w.Completion ⊗[F] E))
variable {ε}
namespace GlobalTheory.FrameIsoReal
theorem _root_.solution (hb : GlobalTheory.IndefiniteRowSideFullHecke.RealRankSubgroupMembership.IsSignFrame σ J ε b) (g : GArch σ J w) :
    Formalism.REAL.coeMatrixAlt ε (frameEquiv σ J h τ b hb g) = GlobalTheory.IndefiniteRowSideFullHecke.RealRankSubgroupMembership.inFrame σ J τ b g := frameHom_val σ J h τ b hb g
end GlobalTheory.FrameIsoReal
