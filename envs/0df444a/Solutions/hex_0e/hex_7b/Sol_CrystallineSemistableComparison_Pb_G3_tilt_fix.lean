-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.G3.tilt_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:19:42.115961+00:00
-- url     : https://prove2.me/submissions/1e69141c-2393-4e72-a27b-596954595452

import Mathlib
import Definitions.hex_6f.hex_d3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_IsUnitWitt
import Definitions.hex_a8.hex_0c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BcrisRegularPeriodRing
import Definitions.hex_43.hex_a9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_WFixAlg
import Definitions.hex_05.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_NormLLtOne
import Theorems.hex_c7.hex_24.Thm_CrystallineSemistableComparison_Pb_G3_norm_l_lt_one
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_1f.hex_57.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_mk_untilt
import Theorems.hex_7e.hex_51.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_untilt_eq_zero_iff
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.G3
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.Pb.G3
theorem _root_.solution (r : Res l K) (σ : Gal(PadicAlgCl l/K)) (c : r.k) (f : ℕ) (hf : 0 < f) (hc : c ^ (l ^ f) = c) :
    preTiltMap l (galCp σ : ℂ_[l] →+* ℂ_[l]) (AInf.norm_galCp_toRingHom σ) (r.s c) = r.s c := by
  set τ := preTiltMap l (galCp σ : ℂ_[l] →+* ℂ_[l]) (AInf.norm_galCp_toRingHom σ) with hτ
  obtain ⟨x, rfl⟩ := r.surj c
  set a := r.s (r.ρ x) with ha
  have hd : (τ a - a) ^ (l ^ f) = τ a - a := by
    rw [sub_pow_char_pow, ← map_pow, ha, ← map_pow, hc]
  have h1 : ‖((PreTilt.untilt (τ a) : OC l) : ℂ_[l]) - ((PreTilt.untilt a : OC l) : ℂ_[l])‖ < 1 := by
    have hx := r.hs x
    rw [← ha] at hx
    push_cast at hx
    have e1 : ((PreTilt.untilt (τ a) : OC l) : ℂ_[l]) = galCp σ ((PreTilt.untilt a : OC l) : ℂ_[l]) :=
      coe_untilt_preTiltMap _ _ a
    have e2 : galCp σ ((okToOC l K x : OC l) : ℂ_[l]) = ((okToOC l K x : OC l) : ℂ_[l]) :=
      congrArg Subtype.val (galOC_okToOC σ x)
    have h2 : ‖((PreTilt.untilt (τ a) : OC l) : ℂ_[l]) - ((okToOC l K x : OC l) : ℂ_[l])‖ < 1 := by
      rw [e1, ← e2, ← map_sub]
      exact (AInf.norm_galCp_toRingHom σ _).trans_lt hx
    have e3 : ((PreTilt.untilt (τ a) : OC l) : ℂ_[l]) - ((PreTilt.untilt a : OC l) : ℂ_[l]) =
        (((PreTilt.untilt (τ a) : OC l) : ℂ_[l]) - ((okToOC l K x : OC l) : ℂ_[l])) +
          -(((PreTilt.untilt a : OC l) : ℂ_[l]) - ((okToOC l K x : OC l) : ℂ_[l])) := by ring
    rw [e3]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h2 (by rw [norm_neg]; exact hx))
  have h3 : ‖((PreTilt.untilt (τ a - a) : OC l) : ℂ_[l])‖ < 1 := by
    have hm : Ideal.Quotient.mk (Ideal.span {((l : ℕ) : OC l)}) (PreTilt.untilt (τ a - a)) =
        Ideal.Quotient.mk (Ideal.span {((l : ℕ) : OC l)}) (PreTilt.untilt (τ a) - PreTilt.untilt a) := by
      simp only [IsPerfectoidField.mk_untilt, map_sub]
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 hm)
    have e4 : ((PreTilt.untilt (τ a - a) : OC l) : ℂ_[l]) = (((z * (l : OC l) : OC l)) : ℂ_[l]) +
        (((PreTilt.untilt (τ a) : OC l) : ℂ_[l]) - ((PreTilt.untilt a : OC l) : ℂ_[l])) := by
      rw [hz]; push_cast; ring
    rw [e4]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ h1)
    push_cast
    rw [norm_mul]
    calc ‖(z : ℂ_[l])‖ * ‖((l : ℕ) : ℂ_[l])‖ ≤ 1 * ‖((l : ℕ) : ℂ_[l])‖ :=
          mul_le_mul_of_nonneg_right (mem_normInteger.1 z.2) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact norm_l_lt_one
  have h4 : ‖((PreTilt.untilt (τ a - a) : OC l) : ℂ_[l])‖ ^ (l ^ f) = ‖((PreTilt.untilt (τ a - a) : OC l) : ℂ_[l])‖ := by
    conv_rhs => rw [← hd]
    rw [map_pow, SubmonoidClass.coe_pow, norm_pow]
  have h5 : ‖((PreTilt.untilt (τ a - a) : OC l) : ℂ_[l])‖ = 0 := by
    by_contra hne
    have hpos := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have hl : 1 < l ^ f := Nat.one_lt_pow hf.ne' (Fact.out : l.Prime).one_lt
    exact (pow_lt_self_of_lt_one₀ hpos h3 hl).ne h4
  have h6 : PreTilt.untilt (τ a - a) = 0 := Subtype.ext (by rw [norm_eq_zero.1 h5]; rfl)
  exact sub_eq_zero.1 ((IsPerfectoidField.untilt_eq_zero_iff l).1 h6)
end CrystallineSemistableComparison.Pb.G3
