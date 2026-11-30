-- Prove2me | solution 1 for Formalism.L2.Pj.In66.phiCy_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:31:44.774326+00:00
-- url     : https://prove2.me/submissions/7db47e5d-7ead-4bf2-8d9d-1c06c3b028a5

import Definitions.hex_48.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_ResChPrime
import Definitions.hex_89.hex_0a.Def_Formalism_LocalToGlobal_ProjectiveLattices_PhiSetPullSub
import Theorems.hex_62.hex_a3.Thm_Formalism_L2_Pj_LocView_phiCy_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.BasicNotions Formalism.MainNotions NumberField
open Formalism.L2.Pj.In66
variable {D : D7} {Q : Par D} (G : In66 Q)
namespace Formalism.L2.Pj.In66
theorem _root_.solution (hL : G.PinLat) {j : ℕ} (hj : 1 ≤ j) (hm : j < D.R.m) {la : IsDedekindDomain.HeightOneSpectrum (𝓞 Q.c.F)}
    {z : PointsOfFlagModel.Pt (G.Tw j (WeightAlgebra.resCh la)) .yy} (hz : G.IsAlgPt j la z) {η} (hr : G.rel j (WeightAlgebra.resCh la) η z)
    (A : DatAt ((G.Tw j (WeightAlgebra.resCh la)).Y z.1) z.2.2.1)
    (bA : ModuliIntegralCharts.SymB (fun x : D.host.E => D.host.conj x) A.Ylat)
    (hb : ∀ a b, (bA : A.Ylat →ₗ[ℤ] A.Ylat →ₗ[ℤ] ℝ) a b = A.beta a b) :
    (G.P.loc (G.dat j) (WeightAlgebra.resCh la)).phiCy η = ModuliIntegralCharts.phiC (fun x : D.host.E => D.host.conj x) bA := by
  have h := hL j hj hm la z hz η hr A
  exact h.elim fun e he => LocView.phiCy_of _ η e bA fun a b => (hb _ _).trans (he a b)
end Formalism.L2.Pj.In66
