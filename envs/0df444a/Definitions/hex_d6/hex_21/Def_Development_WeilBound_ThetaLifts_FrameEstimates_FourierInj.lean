-- Prove2me | Definitions.hex_d6.hex_21.Def_Development_WeilBound_ThetaLifts_FrameEstimates_FourierInj
-- name    : Development_WeilBound_ThetaLifts_FrameEstimates_FourierInj
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:55:48.018279+00:00
-- url     : https://prove2.me/theorems/d621a9ad-a1e6-557a-b5bb-548f791f52d8
-- title:
--   Fourier Inj
-- statement:
--   Definitions and structural lemmas for Fourier Inj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/FourierInj.lean

import Mathlib
import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_0f.hex_cc.Def_Development_WeilBound_ThetaLifts_FrameEstimates_FourierInjA
import Definitions.hex_fc.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariant
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_homeomorphMixedSpace_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKEst
open scoped NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels BoundedContinuousFunction
namespace FourInj
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
open scoped Classical in
variable (F κ) in

def split : (κ → AF F) ≃ₜ+ ((κ → mixedEmbedding.mixedSpace F) × (κ → FiniteAdeleRing (𝓞 F) F)) where
  toFun x := (fun i => InfiniteAdeleRing.ringEquiv_mixedSpace F (x i).1, fun i => (x i).2)
  invFun p := fun i => (((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (p.1 i), p.2 i) :
    InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F)
  left_inv x := funext fun i => Prod.ext (RingEquiv.symm_apply_apply _ _) rfl
  right_inv p := Prod.ext (funext fun i => RingEquiv.apply_symm_apply _ _) rfl
  map_add' x y := Prod.ext (funext fun i => map_add (InfiniteAdeleRing.ringEquiv_mixedSpace F) (x i).1 (y i).1) rfl
  continuous_toFun := Continuous.prodMk
    (continuous_pi fun i => (GroundTheory.Global.homeomorphMixedSpace F).continuous.comp
      (continuous_fst.comp (continuous_apply i)))
    (continuous_pi fun i => continuous_snd.comp (continuous_apply i))
  continuous_invFun := continuous_pi fun i => by
    have h : ⇑(InfiniteAdeleRing.ringEquiv_mixedSpace F).symm = (GroundTheory.Global.homeomorphMixedSpace F).symm := by
      funext z
      apply (GroundTheory.Global.homeomorphMixedSpace F).injective
      rw [Homeomorph.apply_symm_apply, GroundTheory.Global.homeomorphMixedSpace_apply, RingEquiv.apply_symm_apply]
    refine Continuous.prodMk ?_ ((continuous_apply i).comp continuous_snd)
    rw [h]
    exact (GroundTheory.Global.homeomorphMixedSpace F).symm.continuous.comp ((continuous_apply i).comp continuous_fst)
end FourInj
end PositivityTheory.ThKEst
end


