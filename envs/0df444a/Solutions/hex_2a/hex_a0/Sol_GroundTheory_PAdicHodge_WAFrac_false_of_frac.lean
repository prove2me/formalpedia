-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.false_of_frac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T01:54:18.576477+00:00
-- url     : https://prove2.me/submissions/57659107-a64d-4b34-8e39-d9cbbadc49fe

import Mathlib
import Definitions.hex_fe.hex_f4.Def_GroundTheory_PAdicHodge_WAFracFinal
import Definitions.hex_08.hex_0b.Def_GroundTheory_PAdicHodge_ExistsFactorAnn
import Definitions.hex_68.hex_09.Def_GroundTheory_PAdicHodge_WAFracMain
import Theorems.hex_be.hex_7d.Thm_GroundTheory_PAdicHodge_WAFrac_inv_p_le_inRad
import Theorems.hex_88.hex_06.Thm_GroundTheory_PAdicHodge_WAFrac_exists_pow_mem_span
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_20.hex_2b.Thm_GroundTheory_PAdicHodge_TeichLift_exists_factor_ann
import Theorems.hex_d0.hex_0d.Thm_GroundTheory_PAdicHodge_WAFrac_annNorm_bcrisToAnn_pos
import Theorems.hex_fa.hex_1c.Thm_GroundTheory_PAdicHodge_WAFrac_annRes_bcrisToAnn
import Theorems.hex_e5.hex_03.Thm_GroundTheory_PAdicHodge_WAFrac_false_of_mul_eq_tTilde_pow
import Theorems.hex_2a.hex_d5.Thm_GroundTheory_PAdicHodge_WAFrac_isDomain_bCrisPlus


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
open GroundTheory.PAdicHodge.WAFrac
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WABridge WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔽" => frob ℂ_[p] p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {a b : BCrisPlus ℂ_[p] p}
  (hrel : ∀ σ : Gal(PadicAlgCl p/K), σ • a * b - a * σ • b =
    algebraMap ℚ_[p] (BCrisPlus ℂ_[p] p) (kummerC hε hζ σ : ℚ_[p]) * periodTPlus hε * σ • b * b)
set_option maxHeartbeats 3200000
include hrel
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution [FiniteDimensional ℚ_[p] K] (hb : b ≠ 0)
    (hφ : phiPlus ℂ_[p] p a * b = (p : BCrisPlus ℂ_[p] p) * a * phiPlus ℂ_[p] p b) : False := by
  have := isDomain_bCrisPlus (p := p)
  set w := bcrisToAnn (ρ0 := radBig (p := p)) hσSmall b with hwdef
  have hw : ∀ r, 0 < (𝓣).annNorm _ _ r w := annNorm_bcrisToAnn_pos hσSmall hb
  obtain ⟨l, u, hl, hu, hfac⟩ := (𝓣).exists_factor_ann w hw (ρ1 := radRho (p := p))
    (σ1 := inRad p (radRho (p := p))) radRho_lt_radBig radSmall_lt_inRad
  obtain ⟨m, c, hmc⟩ := exists_pow_mem_span hε hζ hrel hb l hl
  set J := denIdealS (p := p) a b
  have hbI : b ∈ denSet a b := ⟨a, mul_comm b a⟩
  have hwJ : resS w ∈ J := Ideal.subset_span ⟨b, hbI, rfl⟩
  have hprod : (l.map fun P => (𝓣).ξAnn P.1).prod ∈ J := by
    have e : (l.map fun P => (𝓣).ξAnn P.1).prod = resS w * ((hu.unit⁻¹ : (AnnS (p := p))ˣ) : AnnS (p := p)) := by
      rw [resS, hfac, mul_assoc, IsUnit.mul_val_inv, mul_one]
    rw [e]; exact Ideal.mul_mem_right _ _ hwJ
  set t' := (𝓣).toAnn (radRho (p := p)) (inRad p (radRho (p := p))) (tTildeExt p ε (radRho (p := p)))
  have htJ : t' ^ m ∈ J := by
    have := add_mem hmc (Ideal.mul_mem_left J c hprod)
    rwa [sub_add_cancel] at this
  have hY : ∃ Y, Y * resS (bcrisToAnn hσSmall b) = t' ^ m * resS (bcrisToAnn hσSmall a) := by
    refine Submodule.span_induction (p := fun x _ => ∃ Y, Y * resS (bcrisToAnn hσSmall b) =
      x * resS (bcrisToAnn hσSmall a)) ?_ ?_ ?_ ?_ htJ
    · rintro x ⟨β, ⟨γ, hγ⟩, rfl⟩
      exact ⟨resS (bcrisToAnn hσSmall γ), by rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, hγ]⟩
    · exact ⟨0, by rw [zero_mul, zero_mul]⟩
    · rintro x y - - ⟨Y₁, h₁⟩ ⟨Y₂, h₂⟩
      exact ⟨Y₁ + Y₂, by rw [add_mul, h₁, h₂, add_mul]⟩
    · rintro c' x - ⟨Y, h⟩
      exact ⟨c' * Y, by rw [mul_assoc, h, smul_eq_mul, mul_assoc]⟩
  obtain ⟨Y, hY⟩ := hY
  rw [resS, annRes_bcrisToAnn, annRes_bcrisToAnn] at hY
  exact false_of_mul_eq_tTilde_pow hε hζ (radRho (p := p)) inv_p_le_inRad radRho_lt_radBig.le hb hφ hrel hY
end GroundTheory.PAdicHodge.WAFrac
