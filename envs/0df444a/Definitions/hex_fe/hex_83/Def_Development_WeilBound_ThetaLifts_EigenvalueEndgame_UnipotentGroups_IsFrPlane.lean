-- Prove2me | Definitions.hex_fe.hex_83.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_IsFrPlane
-- name    : Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_IsFrPlane
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T12:50:36.962258+00:00
-- url     : https://prove2.me/theorems/fe83ca2c-2577-53a8-8e8c-83edcd054d85
-- title:
--   Is Fr Plane
-- statement:
--   Definitions and structural lemmas for Is Fr Plane, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/UnipotentGroups/IsFrPlane.lean

import Definitions.hex_2d.hex_b4.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_ContinuousExpG
import Definitions.hex_ca.hex_6a.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAd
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
namespace PositivityTheory.ThKEnd.Grp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKG.Tow.Levi
variable {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H : Plane E d d₁}
variable (σ) in

def fa (J : Matrix (Fin d) (Fin d) E) (w z : Fin d → AE F E) : AE F E := w ⬝ᵥ incM F J *ᵥ fun i => cA σ (z i)
def Par {J : Matrix (Fin d) (Fin d) E} (x : Fin d → E) (t : (AE F E)ˣ) (m : UA σ J) : Prop :=
  mat m *ᵥ incV F x = t.1 • incV F x ∧ ∀ w, fa σ J w (incV F x) = 0 → ∃ a : AE F E, mat m *ᵥ w = w + a • incV F x
section Par
variable {J : Matrix (Fin d) (Fin d) E} {x x' : Fin d → E} {s t : (AE F E)ˣ} {m m' g : UA σ J}
end Par
end PositivityTheory.ThKEnd.Grp
end


