-- Prove2me | solution 1 for Formalism.MainNotions.J.tops_share_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:09:26.413535+00:00
-- url     : https://prove2.me/submissions/8d891b6b-e846-4740-815d-40a9420ba5e8

import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_be.hex_4b.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSa
import Theorems.hex_5c.hex_64.Thm_Formalism_MainNotions_J_delta1_pos
import Theorems.hex_c8.hex_09.Thm_Formalism_MainNotions_J_badOrb_TT
import Theorems.hex_d4.hex_99.Thm_Formalism_MainNotions_J_primes_eq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.MainNotions.G
open scoped BigOperators
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.J
theorem _root_.solution (D : D7) (L : SizeData₂ D) (X : Inst D L) (Cb S : ℝ) (hCb : 0 ≤ Cb)
    (h : TopsOK X Cb D.host.TT) (hS : ∑ p ∈ largeOrderResiduePrimes L, Real.log p / p ≤ S)
    (hbig : 8 * Cb * S ≤ L.sc.x ^ L.sc.eps) : Formalism.MainNotions.AuxBlock8.adm2 D L X := by
  classical
  obtain ⟨h1, h2, h3⟩ := h
  have hx : 0 < L.sc.x := by linarith [L.sc.one_lt_alt]
  have hδ := delta1_pos L.sc
  have hc0 : ∀ p ∈ largeOrderResiduePrimes L, IsResidueClassZero D p := by
    intro p hp
    unfold largeOrderResiduePrimes at hp
    exact (Finset.mem_filter.mp hp).2.2.1
  have hS0 : 0 ≤ S := le_trans (Finset.sum_nonneg
    (fun p _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))) hS
  have hx2 : 0 ≤ L.sc.x ^ (-2 : ℝ) := Real.rpow_nonneg hx.le _
  have hco : 0 ≤ 4 * (Cb * L.sc.x ^ (-2 : ℝ)) * L.sc.delta1 * D.R.n :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hCb hx2)) hδ.le) (Nat.cast_nonneg _)
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  unfold AuxBlock8.BTT
  rw [primes_eq L]
  calc ∑ p ∈ largeOrderResiduePrimes L, Real.log p / p *
          ((D.host.TT.filter (fun t => ¬ Good X p (X.bs (stepP D p) t))).card : ℝ)
      = ∑ p ∈ largeOrderResiduePrimes L, Real.log p / p *
          ((D.host.TT.filter (fun t => BadOrb X (hP D p) t D.host.TT)).card : ℝ) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.filter_congr (fun t _ => (badOrb_TT X (hc0 p hp) t).symm)]
    _ ≤ 4 * (Cb * L.sc.x ^ (-2 : ℝ)) * L.sc.delta1 * D.R.n * ∑ p ∈ largeOrderResiduePrimes L, Real.log p / p := h3
    _ ≤ 4 * (Cb * L.sc.x ^ (-2 : ℝ)) * L.sc.delta1 * D.R.n * S := mul_le_mul_of_nonneg_left hS hco
    _ ≤ (D.host.TT.card : ℝ) * L.sc.x ^ (-2 + L.sc.eps) := by
        rw [Real.rpow_add hx]
        have hCS : 0 ≤ Cb * S := mul_nonneg hCb hS0
        have hT : L.sc.delta1 * D.R.n ≤ 2 * D.host.TT.card := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hT (mul_nonneg hx2 hCS),
          mul_le_mul_of_nonneg_left hbig (mul_nonneg hx2 (Nat.cast_nonneg D.host.TT.card : (0 : ℝ) ≤ _))]
end Formalism.MainNotions.J
