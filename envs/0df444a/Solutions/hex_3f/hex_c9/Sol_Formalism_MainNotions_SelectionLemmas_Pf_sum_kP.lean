-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.sum_kP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:29:42.352733+00:00
-- url     : https://prove2.me/submissions/0b684734-97f0-400c-8b2b-1fab17b20c96

import Definitions.hex_f3.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumPosOfPer
import Definitions.hex_49.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrameZeroStrictMono
import Theorems.hex_ae.hex_62.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_aP
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_e9.hex_06.Thm_Formalism_MainNotions_SelectionLemmas_Pf_basics
import Theorems.hex_d8.hex_ec.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_late_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Finset Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (hX : X.Hyp p K) (hLa : (1088 : ℝ) ≤ X.CLa) (hk : (1088 : ℝ) ≤ X.Ck) (j x : ℤ)
    (hx : x ∈ X.toLate j) : (r + K) * X.Pz p K j x ≤ X.a' p K (posOf n' x) := by
  have B := basics hX
  have h := sum_aP hX hLa hk j x (sum_late_mem hx).1
  have hP : (0 : ℝ) < (p : ℝ) ^ (X.F.dist j x + X.Rj p K j) := by
    have : (0 : ℝ) < p := by linarith [B.p1]
    positivity
  have h1 : Dat.k (r := r) K ≤ X.Y * Dat.k (r := r) K ^ 2 * (X.Ns : ℝ) := by
    have hk0 : (0 : ℝ) < Dat.k (r := r) K := by linarith [B.k5]
    have a1 : Dat.k (r := r) K ≤ Dat.k (r := r) K ^ 2 := by nlinarith [B.k5]
    have a2 : Dat.k (r := r) K ^ 2 ≤ X.Y * Dat.k (r := r) K ^ 2 := le_mul_of_one_le_left (by positivity) B.Y1
    have a3 : X.Y * Dat.k (r := r) K ^ 2 ≤ X.Y * Dat.k (r := r) K ^ 2 * (X.Ns : ℝ) :=
      le_mul_of_one_le_right (by have := B.Y1; positivity) B.Ns1
    linarith
  have h2 := mul_le_mul_of_nonneg_right h1 hP.le
  have h3 : Dat.k (r := r) K * (p : ℝ) ^ (X.F.dist j x + X.Rj p K j) ≤ (X.a' p K (posOf n' x) : ℝ) := by
    have : 0 ≤ X.Y * Dat.k (r := r) K ^ 2 * (X.Ns : ℝ) * (p : ℝ) ^ (X.F.dist j x + X.Rj p K j) := by
      have := B.Y1; have := B.Ns1; positivity
    linarith
  unfold Dat.k at h3
  unfold Dat.Pz
  exact_mod_cast h3
end Formalism.MainNotions.SelectionLemmas.Pf
