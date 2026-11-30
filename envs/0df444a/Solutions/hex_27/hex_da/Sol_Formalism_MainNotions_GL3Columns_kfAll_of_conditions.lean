-- Prove2me | solution 1 for Formalism.MainNotions.GL3Columns.kfAll_of_conditions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:14:21.388316+00:00
-- url     : https://prove2.me/submissions/8f6a27f0-1773-4573-87ce-a0a70e52130d

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_34.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_KerTiesI
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Theorems.hex_5f.hex_e0.Thm_Formalism_MainNotions_GL3Columns_KFTie_unUnit_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GL3Columns
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.StandardLatticesGL3
open Formalism.MainNotions.G
namespace Formalism.MainNotions.GL3Columns
theorem _root_.solution {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {e : FamE D} {Q : DtAd D} (hp : aux₃ D cc δ e Q)
    {Dx : DivX D} {Tw : TwForms D} {E : KerEnt D Dx Tw} {O : ∀ u μ, LiftObj D (D.chTw u μ)}
    (idl : D.Dt ⧸ D.UO → IdE D) (hi : RelDetPinned D idl) (hu : rhoUse D)
    (h3 : ∀ u μ, rhoThreeOf D (D.chTw u μ) (O u μ).mt)
    (hK : ∀ u μ, ∀ i < D.R.m, liftTieH D (O u μ) i (dgNu D u i)) (hT : ∀ u μ, ThAlg (O u μ)) (hR : ∀ u μ, RhoAlg (O u μ)) :
    kfAll E O := by
  intro u μ w hL T
  obtain ⟨hdB, hkf⟩ := (hp.2.2.2.2.2.1) Dx Tw E u μ (O u μ) w hL T
  obtain ⟨h1, h2⟩ := hkf (hK u μ) (hT u μ) (hR u μ)
  exact ⟨h1, h2, KFTie.unUnit_of T idl hi ((hu u (D.chTw u μ) (O u μ).mt (h3 u μ)).2.2) hdB⟩
end Formalism.MainNotions.GL3Columns
