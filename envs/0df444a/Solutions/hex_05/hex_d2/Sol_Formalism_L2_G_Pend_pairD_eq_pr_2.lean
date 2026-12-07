-- Prove2me | solution 2 for Formalism.L2.G.Pend.pairD_eq_pr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:15:14.507293+00:00
-- url     : https://prove2.me/submissions/d822cdfa-1f3c-47b0-8db5-5af54a271799

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
  (j : ℕ) (B : ∀ v : X.Pl, GL (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v))
open Classical
theorem solution (P : DA X Kc j) (f : MvPowerSeries (X.ZA j) Kc) :
    pairD X Kc j P f = pr (GoodDeg X j) P f := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
