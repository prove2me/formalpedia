-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.not_forall_gal_smul_sub_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T02:07:32.171706+00:00
-- url     : https://prove2.me/submissions/5187fa4d-79e9-49bf-bda4-d0a4874328a3

import Mathlib
import Definitions.hex_68.hex_09.Def_GroundTheory_PAdicHodge_WAFracMain
import Definitions.hex_b0.hex_70.Def_GroundTheory_PAdicHodge_WAFracGeneric
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
import Definitions.hex_40.hex_29.Def_GroundTheory_PAdicHodge_WAFracB
import Theorems.hex_6d.hex_1f.Thm_GroundTheory_PAdicHodge_WAFrac_map_map_ne_zero
import Theorems.hex_5f.hex_17.Thm_GroundTheory_PAdicHodge_WAFrac_map_zero_sub_zero_eq
import Theorems.hex_c3.hex_2e.Thm_GroundTheory_PAdicHodge_WAFrac_cross_of_smul_div_sub
import Theorems.hex_0c.hex_a4.Thm_GroundTheory_PAdicHodge_WAFrac_false_of_bCris_pair
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_d3.hex_11.Thm_GroundTheory_PAdicHodge_ACris_iotaB_galB
import Theorems.hex_7b.hex_52.Thm_GroundTheory_PAdicHodge_ACris_iotaB_injective
import Theorems.hex_85.hex_8f.Thm_GroundTheory_PAdicHodge_ACris_not_forall_galB_sub_eq_kummerC
import Theorems.hex_5b.hex_1d.Thm_GroundTheory_PAdicHodge_WAFrac_galB_injective
import Theorems.hex_b8.hex_cd.Thm_GroundTheory_PAdicHodge_exists_eq_div_of_mem_closure_range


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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
open ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
  {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
set_option maxHeartbeats 4000000
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution [FiniteDimensional ℚ_[p] K] {y : 𝔹dR} (hy : y ∈ fracBCris hε hζ) :
    ¬ ∀ σ : Gal(PadicAlgCl p/K), σ • y - y =
      iotaB hε hζ (algebraMap ℚ_[p] (BCris hε) (kummerC hε hζ σ : ℚ_[p]) * periodTCris hε) := by
  intro h
  obtain ⟨a, b, rfl⟩ := exists_eq_div_of_mem_closure_range (iotaB hε hζ) hy
  by_cases hb : b = 0
  · refine not_forall_galB_sub_eq_kummerC hε hζ (K := K) 0 fun σ => ?_
    have h1 := h σ
    have h0 : iotaB hε hζ a / iotaB hε hζ b = 0 := by rw [hb, map_zero, div_zero]
    rw [h0, smul_zero, sub_zero] at h1
    exact map_zero_sub_zero_eq (galB hε σ) (iotaB_injective hε hζ (h1.symm.trans (map_zero _).symm))
  have hιb : iotaB hε hζ b ≠ 0 := fun h0 => hb (iotaB_injective hε hζ (by rw [h0, map_zero]))
  refine false_of_bCris_pair hε hζ (K := K) (a := a) hb fun σ => ?_
  have hιgb : iotaB hε hζ (galB hε σ b) ≠ 0 :=
    map_map_ne_zero (iotaB hε hζ) (iotaB_injective hε hζ) (galB hε σ) (galB_injective hε σ) hb
  exact cross_of_smul_div_sub (iotaB hε hζ) (iotaB_injective hε hζ)
    (fun σ : Gal(PadicAlgCl p/K) => galB hε σ) (fun σ z => iotaB_galB hε hζ σ z) σ hιb hιgb (h σ)
end GroundTheory.PAdicHodge.WAFrac
