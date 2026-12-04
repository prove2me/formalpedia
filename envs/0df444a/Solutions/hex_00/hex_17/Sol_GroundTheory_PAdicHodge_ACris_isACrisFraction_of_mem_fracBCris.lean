-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.isACrisFraction_of_mem_fracBCris
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:31:28.504544+00:00
-- url     : https://prove2.me/submissions/efb66efb-f095-4452-97ae-ddbd04889c4e

import Mathlib
import Definitions.hex_55.hex_8c.Def_GroundTheory_PAdicHodge_BCrisNewtonFrac
import Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
import Theorems.hex_b8.hex_cd.Thm_GroundTheory_PAdicHodge_exists_eq_div_of_mem_closure_range
import Theorems.hex_af.hex_2b.Thm_GroundTheory_PAdicHodge_mul_eq_mul_of_eqs
import Theorems.hex_5b.hex_24.Thm_GroundTheory_PAdicHodge_ACris_exists_iotaB_mul_eq
import Theorems.hex_f7.hex_4c.Thm_GroundTheory_PAdicHodge_ACris_iota_ne_zero
import Theorems.hex_04.hex_38.Thm_GroundTheory_PAdicHodge_ACris_mul_ne_zero_aCris
import Theorems.hex_dd.hex_ab.Thm_GroundTheory_PAdicHodge_ACris_one_ne_zero_aCris
import Theorems.hex_42.hex_57.Thm_GroundTheory_PAdicHodge_injective_algClToBdR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
open _root_.WittVector Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {y : PadicAlgCl p}
    (hy : algClToBdRField p y ∈ fracBCris hε hζ) : IsACrisFraction y := by
  by_cases hy0 : y = 0
  · rw [hy0]; exact ⟨0, 1, one_ne_zero_aCris, by rw [map_zero, map_zero, zero_mul]⟩
  obtain ⟨u, v, huv⟩ := exists_eq_div_of_mem_closure_range (iotaB hε hζ) hy
  have hinj : Function.Injective (algebraMap 𝔹 𝔹dR) := IsFractionRing.injective 𝔹 𝔹dR
  have e : algebraMap 𝔹 𝔹dR (algClToBdR p y) = algClToBdRField p y := rfl
  have hyne : algClToBdRField p y ≠ 0 := fun h0 =>
    hy0 (injective_algClToBdR p (hinj (by rw [e, h0, map_zero, map_zero])))
  have hv : iotaB hε hζ v ≠ 0 := fun h0 => hyne (by rw [huv, h0, div_zero])
  have h1 : algClToBdRField p y * iotaB hε hζ v = iotaB hε hζ u := by
    rw [huv, div_mul_cancel₀ _ hv]
  obtain ⟨wu, su, hsu, hu⟩ := exists_iotaB_mul_eq hε hζ u
  obtain ⟨wv, sv, hsv, hv'⟩ := exists_iotaB_mul_eq hε hζ v
  have hwv : wv ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero] at hv'
    exact mul_ne_zero hv ((map_ne_zero_iff _ hinj).2 (iota_ne_zero hsv)) hv'
  refine ⟨wu * sv, wv * su, mul_ne_zero_aCris hwv hsu, hinj ?_⟩
  rw [map_mul, map_mul, map_mul, map_mul, map_mul, e]
  exact mul_eq_mul_of_eqs h1 hu hv'
end GroundTheory.PAdicHodge.ACris
