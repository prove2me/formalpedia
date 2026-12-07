-- Prove2me | solution 1 for GlobalTheory.LTPeriodKerSq.not_sq_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:22:30.792157+00:00
-- url     : https://prove2.me/submissions/f729711b-2fe2-44bc-a691-680fafdea8bb

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_35.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTatePeriodThetaKernel
import Theorems.hex_ef.hex_92.Thm_GlobalTheory_LTPeriodKerSq_intToOC_mem_max
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_a6.hex_d5.Thm_GlobalTheory_AinfK_dvd_thetaK_sub
import Theorems.hex_de.hex_5e.Thm_GlobalTheory_AinfK_red_teich
import Theorems.hex_f4.hex_eb.Thm_GlobalTheory_AinfK_thetaK_eta
import Theorems.hex_4c.hex_29.Thm_GlobalTheory_AinfK_thetaK_inO
import Theorems.hex_cc.hex_a4.Thm_GlobalTheory_Decompl_Near_pow_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.AinfK GroundTheory.LocalField.FormalGroup GlobalTheory.AcrisK
open GlobalTheory.Prism IsLocalRing
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.LTPeriodKerSq
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l}
namespace GlobalTheory.LTPeriodKerSq
theorem _root_.solution {π : ↥(OL K)} (hπ : Irreducible π) {p : PreTilt (OC l) l} (hp : p.untilt = intToOC K π)
    (r : ℕ) {u v : AK K} (hu : u = inO K π * v + v ^ (r + 2))
    (hs : eta π p ^ 2 ∣ inO K π + u ^ (r + 1)) : False := by
  have hϖm := intToOC_mem_max hπ
  obtain ⟨c, hc⟩ := hs
  have hθ : intToOC K π + thetaK K u ^ (r + 1) = 0 := by
    have := congrArg (thetaK K) hc
    rwa [map_add, map_pow, thetaK_inO, map_mul, map_pow, thetaK_eta hp, zero_pow two_ne_zero, zero_mul] at this
  have hre : red K (eta π p) = p := by
    rw [eta, map_sub, red_teich, red_inO_eq_zero hπ.not_isUnit, sub_zero]
  have hr : red K v ^ ((r + 2) * (r + 1)) = p ^ 2 * red K c := by
    have := congrArg (red K) hc
    rw [map_add, red_inO_eq_zero hπ.not_isUnit, zero_add, map_pow, hu, map_add, map_mul,
      red_inO_eq_zero hπ.not_isUnit, zero_mul, zero_add, map_pow, map_mul, map_pow, hre, ← pow_mul] at this
    exact this
  have ha : (red K v).untilt ^ ((r + 2) * (r + 1)) = intToOC K π ^ 2 * (red K c).untilt := by
    have := congrArg PreTilt.untilt hr
    rwa [map_pow, map_mul, map_pow, hp] at this
  obtain ⟨d, hd⟩ := dvd_thetaK_sub hπ v
  have hz1 : thetaK K u = intToOC K π * thetaK K v + thetaK K v ^ (r + 2) := by
    rw [hu, map_add, map_mul, thetaK_inO, map_pow]
  have hmp : (maximalIdeal (OC l)).IsPrime := inferInstance
  have ham : (red K v).untilt ∈ maximalIdeal (OC l) :=
    hmp.mem_of_pow_mem ((r + 2) * (r + 1)) (by
      rw [ha]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hϖm 2 two_pos))
  have hz2m : thetaK K v ∈ maximalIdeal (OC l) := by
    rw [show thetaK K v = (red K v).untilt + intToOC K π * d by linear_combination hd]
    exact Ideal.add_mem _ ham (Ideal.mul_mem_right _ _ hϖm)
  have hS : (∑ i ∈ Finset.range (r + 2), thetaK K v ^ i * (red K v).untilt ^ (r + 2 - 1 - i)) ∈
      maximalIdeal (OC l) := Ideal.sum_mem _ fun i _ => by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ ham _ (by omega))
    · exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hz2m _ hi0)
  have e1 := geom_sum₂_mul (thetaK K v) (red K v).untilt (r + 2)
  have e2 := geom_sum₂_mul (thetaK K u) ((red K v).untilt ^ (r + 2)) (r + 1)
  have ha' : ((red K v).untilt ^ (r + 2)) ^ (r + 1) = intToOC K π ^ 2 * (red K c).untilt := by
    rw [← pow_mul, ha]
  set S := ∑ i ∈ Finset.range (r + 2), thetaK K v ^ i * (red K v).untilt ^ (r + 2 - 1 - i)
  set S' := ∑ i ∈ Finset.range (r + 1), thetaK K u ^ i * ((red K v).untilt ^ (r + 2)) ^ (r + 1 - 1 - i)
  have key : intToOC K π * (1 + intToOC K π * (red K c).untilt + S' * (thetaK K v + S * d)) = 0 := by
    linear_combination hθ + e2 - ha' - S' * hz1 + S' * e1 - S' * S * hd
  have hϖ0 : intToOC K π ≠ 0 := (map_ne_zero_iff _ (GlobalTheory.BKReal.intToOC_injective K)).2 hπ.ne_zero
  have h1 := (mul_eq_zero.1 key).resolve_left hϖ0
  have hmem : (1 : OC l) ∈ maximalIdeal (OC l) := by
    rw [show (1 : OC l) = -(intToOC K π * (red K c).untilt + S' * (thetaK K v + S * d)) by
      linear_combination h1]
    exact neg_mem (Ideal.add_mem _ (Ideal.mul_mem_right _ _ hϖm)
      (Ideal.mul_mem_left _ _ (Ideal.add_mem _ hz2m (Ideal.mul_mem_right _ _ hS))))
  exact (maximalIdeal.isMaximal (OC l)).ne_top ((Ideal.eq_top_iff_one _).2 hmem)
end GlobalTheory.LTPeriodKerSq
