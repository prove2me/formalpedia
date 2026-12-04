-- Prove2me | Definitions.hex_49.hex_28.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowHt
-- name    : Development_WeilBound_ThetaLifts_LeviDeterminants_GrowHt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T16:33:50.982591+00:00
-- url     : https://prove2.me/theorems/4928ceb2-d110-54ee-9e70-02a45339b973
-- title:
--   Grow Ht
-- statement:
--   Definitions and structural lemmas for Grow Ht, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowHt.lean

import Definitions.hex_70.hex_ea.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowDef
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKF0.Grow.Ht
open scoped Matrix NNReal ENNReal Classical TensorProduct
open NumberField IsDedekindDomain Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F : Type} [Field F] [NumberField F]
def evH : AF F →+* mixedEmbedding.mixedSpace F :=
  (InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom.comp (RingHom.fst _ _)
def Sz (m : ℕ) (c : ℝ) (a : AF F) : Prop :=
  ‖evH a‖ ≤ c ∧ ∀ v, evFin F v ((m : AF F) * a) ∈ v.adicCompletionIntegers F
variable {κ : Type} [Fintype κ]
variable (F κ) in

def crd : Pt F κ ≃ₗ[AF F] (κ ⊕ κ → AF F) := (LinearEquiv.sumArrowLequivProdArrow κ κ (AF F) (AF F)).symm
variable {E : Type} [Field E] [NumberField E] [Algebra F E]
end PositivityTheory.ThKF0.Grow.Ht
namespace PositivityTheory.ThKF0.Grow
open scoped Matrix NNReal ENNReal Classical TensorProduct
open NumberField IsDedekindDomain Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Ht
end PositivityTheory.ThKF0.Grow


