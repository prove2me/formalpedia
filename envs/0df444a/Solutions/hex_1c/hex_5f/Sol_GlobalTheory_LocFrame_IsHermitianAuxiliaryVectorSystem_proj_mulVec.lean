-- Prove2me | solution 1 for GlobalTheory.LocFrame.IsHermitianAuxiliaryVectorSystem.proj_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T20:55:59.921517+00:00
-- url     : https://prove2.me/submissions/952ca5da-cb69-4b75-a8df-d4ffd4241448

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_4c.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_StandardOrderExtendedBasisApplyLowBlock
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_56.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FourierJacobiAverage
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_95.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalBasic
import Definitions.hex_75.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOfMemSB
import Definitions.hex_b1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExDownExUpAndExUpExDown
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardAdelicCharacterLocalComponentNeOne
import Definitions.hex_13.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemLevelFunOfIsAutFun
import Definitions.hex_e6.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsHermitianAuxiliaryVectorSystemBesselVectors
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_1e.hex_36.Thm_GlobalTheory_MixModel_gram_conjTranspose


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SplitWeil
open GlobalTheory.AdelicU (splitProj compFin splitEquiv splitEquivIn splitHom isCMExt_host)
open GlobalTheory.EmbChart (tensAt atPlace idem)
open GlobalTheory.StepData (LatFrame reGL)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocFrame
variable {D : D7} {v : HeightOneSpectrum (𝓞 D.host.F)}
open GlobalTheory.RootEx (N embX)
variable {n : Type} [Fintype n] [DecidableEq n] {c : ℕ}
variable (V X : HSp D) (τ : D.host.E →ₐ[D.host.F] Fv D.host.F v)
  (jX : Matrix (Fin V.rank) (Fin X.rank) D.host.E) (a : ℕ → Fin V.rank → D.host.E)
  (γ : LatFrame (Fv D.host.F v) n (Fin X.rank)) (β : LatFrame (Fv D.host.F v) (n ⊕ Fin c) (Fin V.rank))
variable {V X τ jX a γ β} {κ : ℕ → D.host.E} {t : ℕ → Fv D.host.F v}
namespace GlobalTheory.LocFrame
namespace IsHermitianAuxiliaryVectorSystem
theorem _root_.solution (H : IsHermitianAuxiliaryVectorSystem c V X jX a κ) {i : ℕ} (hi : i < c) :
    (X.gram⁻¹ * (jXᴴ * V.gram)) *ᵥ a i = 0 := by
  have h5 := congrArg star (H.perp i hi)
  rw [vecMul_vecMul, star_vecMul, star_star, conjTranspose_mul, gram_conjTranspose, star_zero] at h5
  rw [← mulVec_mulVec, h5, mulVec_zero]
end IsHermitianAuxiliaryVectorSystem
end GlobalTheory.LocFrame
