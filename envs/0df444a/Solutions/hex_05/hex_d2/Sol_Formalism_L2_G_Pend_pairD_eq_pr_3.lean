-- Prove2me | solution 3 for Formalism.L2.G.Pend.pairD_eq_pr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:36:05.94903+00:00
-- url     : https://prove2.me/submissions/7c1d5f26-13e9-4ef3-82c4-4ba7b6446841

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold pairD; try unfold GoodDeg; first | rfl | ring | abel | norm_num | simp_all | grind)
