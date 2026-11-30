-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VS.cg_ad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:49:37.458966+00:00
-- url     : https://prove2.me/submissions/b8e2d4e3-1ba3-41d7-9b73-9d57d0eb3ef3

import Definitions.hex_8a.hex_41.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsDef
import Definitions.hex_9a.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsCg
import Theorems.hex_f4.hex_be.Thm_Formalism_L2_FormalSeriesBounds_VS_cg_of
import Theorems.hex_97.hex_5e.Thm_Formalism_L2_FormalSeriesBounds_VP_actAt_subst
import Theorems.hex_e6.hex_f3.Thm_Formalism_L2_FormalSeriesBounds_VP_ad_at
import Theorems.hex_dc.hex_8f.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_actAt
import Theorems.hex_d6.hex_e3.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_hAt
import Theorems.hex_65.hex_9d.Thm_Formalism_L2_FormalSeriesBounds_VP_constantCoeff_pair_substitution
import Theorems.hex_e0.hex_5d.Thm_Formalism_L2_FormalSeriesBounds_VP_hAt_subst
import Theorems.hex_40.hex_cb.Thm_Formalism_L2_FormalSeriesBounds_VP_integral_pair_substitution
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VS
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  {σ τ : Type} [Finite σ]
variable {A : σ → MvPowerSeries τ C} (hA : ∀ s, MvPowerSeries.constantCoeff (A s) = 0)
include hA
variable (Y : FBChart C V O dd)
namespace Formalism.L2.FormalSeriesBounds.VS
theorem _root_.solution (x : O) {a b : Fin dd → MvPowerSeries τ C} (ha : GImg V A a) (hb : GImg V A b) :
    Cg V A (VP.hAt Y (VP.actAt Y x a) b) (VP.hAt Y a (VP.actAt Y (star x) b)) := by
  obtain ⟨P, hP, e⟩ := ha
  obtain ⟨Q, hQ, e'⟩ := hb
  obtain rfl : (fun i => MvPowerSeries.subst A (P i)) = a := funext e
  obtain rfl : (fun i => MvPowerSeries.subst A (Q i)) = b := funext e'
  have h := cg_of (V := V) hA (F := VP.hAt Y (VP.actAt Y x P) Q) (G := VP.hAt Y P (VP.actAt Y (star x) Q))
    (VP.cc_hAt Y (VP.cc_actAt Y x hP.1) hQ.1) (VP.cc_hAt Y hP.1 (VP.cc_actAt Y _ hQ.1)) (by
      rw [← VP.ad_at Y hP.1 hQ.1]
      exact IntS.subst (VP.constantCoeff_pair_substitution hP.1 hQ.1) (VP.integral_pair_substitution hP.2 hQ.2) (Y.intAd x))
  rwa [VP.hAt_subst Y hA (VP.cc_actAt Y x hP.1) hQ.1, VP.hAt_subst Y hA hP.1 (VP.cc_actAt Y _ hQ.1),
    funext (VP.actAt_subst Y hA hP.1 x), funext (VP.actAt_subst Y hA hQ.1 (star x))] at h
end Formalism.L2.FormalSeriesBounds.VS
