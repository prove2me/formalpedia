-- Prove2me | Definitions.hex_74.hex_ce.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_StabClosed
-- name    : Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_StabClosed
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T13:36:59.030907+00:00
-- url     : https://prove2.me/theorems/74ce2862-e135-54f6-9a5f-6e87ced48aea
-- title:
--   Stab Closed
-- statement:
--   Definitions and structural lemmas for Stab Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/StabClosed.lean

import Definitions.hex_fe.hex_83.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_IsFrPlane
import Definitions.hex_e0.hex_de.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_StageSub
import Theorems.hex_d6.hex_0d.Thm_PositivityTheory_ThKEnd_Grp_inv_vec
import Theorems.hex_fb.hex_f6.Thm_PositivityTheory_ThKG_Tow_Levi_IsFr_stab
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
namespace PositivityTheory.ThKEnd.Two
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEnd.Grp PositivityTheory.ThKG.Tow.Levi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H : Plane E d d₁}
variable (σ W) in

def stab (x : Fin d → E) : Subgroup (UA σ W.J) where
  carrier := {u | mat u *ᵥ incV F x = incV F x}
  one_mem' := Matrix.one_mulVec _
  mul_mem' := fun {a b} ha hb => by
    change (mat a * mat b) *ᵥ _ = _
    rw [← Matrix.mulVec_mulVec, hb, ha]
  inv_mem' := fun ha => inv_vec ha
variable (h : IsCMExt F E σ) (hJ : ∀ i j, σ (W.J j i) = -W.J i j) (hH : IsPlane σ H W W₁)
include h hJ hH
end PositivityTheory.ThKEnd.Two
end


