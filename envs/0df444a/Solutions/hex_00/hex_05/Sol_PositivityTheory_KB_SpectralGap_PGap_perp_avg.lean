-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.PGap.perp_avg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:54:11.139496+00:00
-- url     : https://prove2.me/submissions/e513a5cb-88a2-4874-92c2-bdf51490840f

import Definitions.hex_d7.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AeEqCosetAvgOfMemInvariantSubspace
import Definitions.hex_84.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PGapAng
import Theorems.hex_3a.hex_fa.Thm_PositivityTheory_KB_SpectralGap_PGap_avg_mul_left
import Theorems.hex_fa.hex_ec.Thm_PositivityTheory_KB_SpectralGap_PGap_cls_inner
import Theorems.hex_ca.hex_d6.Thm_PositivityTheory_KB_SpectralGap_PGap_cls_norm_sq
import Theorems.hex_f8.hex_69.Thm_PositivityTheory_KB_SpectralGap_PGap_good_avg
import Theorems.hex_aa.hex_cf.Thm_PositivityTheory_KB_SpectralGap_PGap_integrableOn_mul
import Theorems.hex_f2.hex_6b.Thm_PositivityTheory_KB_SpectralGap_PGap_linv_mul
import Theorems.hex_cd.hex_51.Thm_PositivityTheory_KB_SpectralGap_PGap_mem_W_of_inv
import Theorems.hex_f8.hex_47.Thm_PositivityTheory_KB_SpectralGap_PGap_u_id
import Theorems.hex_1b.hex_5e.Thm_PositivityTheory_KB_SpectralGap_PGap_u_int_eq
import Theorems.hex_c3.hex_51.Thm_PositivityTheory_KB_SpectralGap_PGap_u_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.PGap
variable {Λ S : Type} [Group Λ] [Countable Λ] [Group S] [MeasurableSpace S] [MeasurableMul S]
  {μ : Measure S} [μ.IsMulLeftInvariant] {j : Λ →* S}
  (hU : Unfold) (hj : Function.Injective j) {B : Subgroup Λ} {DB : Set S}
  (hDB : IsFundamentalDomain (B.map j) DB μ)
include hU hj hDB
namespace PositivityTheory.KB.SpectralGap.PGap
theorem _root_.solution {K : Subgroup Λ} (hBK : B ≤ K) (hiK : (B.subgroupOf K).index ≠ 0) {DK : Set S}
    (hDK : IsFundamentalDomain (K.map j) DK μ) {a : S → ℝ} (ha : Good j B μ DB a)
    (hperp : cls j B μ DB a ∈ (W j B μ DB K)ᗮ) : cls j B μ DB (avg j B K a) = 0 := by
  have hm := good_avg hU hj hDB hBK hiK hDK ha
  have hmK : LInv j K (avg j B K a) := u_inv μ hU hj hBK hiK ha.2.1
  have hmW := mem_W_of_inv hU hj hDB hBK hiK hDK hm hmK
  have h0 := Submodule.inner_right_of_mem_orthogonal hmW hperp
  rw [cls_inner hm ha] at h0
  have key : ∫ x in DB, avg j B K a x ^ 2 ∂μ = ∫ x in DB, avg j B K a x * a x ∂μ := by
    have e : (fun x => avg j B K a x ^ 2) = fun x => avg j B K a x * avg j B K a x := by
      funext x; ring
    rw [e, u_int_eq μ hU hj hBK hiK hDK hDB (u := fun x => avg j B K a x * avg j B K a x) (hm.1.mul hm.1) (linv_mul j hm.2.1 hm.2.1)
        (integrableOn_mul hm.2.2 hm.2.2),
      u_int_eq μ hU hj hBK hiK hDK hDB (u := fun x => avg j B K a x * a x) (hm.1.mul ha.1) (linv_mul j hm.2.1 ha.2.1)
        (integrableOn_mul hm.2.2 ha.2.2)]
    congr 2; funext x
    rw [avg_mul_left j hmK, avg_mul_left j hmK, u_id μ hU hj hBK hiK hmK]
  have hn : ‖cls j B μ DB (avg j B K a)‖ ^ 2 = 0 := by rw [cls_norm_sq hm, key, h0]
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hn)
end PositivityTheory.KB.SpectralGap.PGap
