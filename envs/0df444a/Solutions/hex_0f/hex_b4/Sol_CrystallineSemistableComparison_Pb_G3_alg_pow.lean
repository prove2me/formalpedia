-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.G3.alg_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:09:01.631489+00:00
-- url     : https://prove2.me/submissions/970aec83-9798-4280-8e79-d3f9d1507a2e

import Mathlib
import Definitions.hex_6f.hex_d3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_IsUnitWitt
import Definitions.hex_a8.hex_0c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BcrisRegularPeriodRing
import Definitions.hex_43.hex_a9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_WFixAlg
import Theorems.hex_d6.hex_ac.Thm_CrystallineSemistableComparison_Pb_G3_pow_of_alg
import Theorems.hex_3a.hex_b7.Thm_CrystallineSemistableComparison_Pb_G3_rho_iZ
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
theorem _root_.solution (r : Res l K) [FiniteDimensional ℚ_[l] K] (c : r.k) : ∃ f : ℕ, 0 < f ∧ c ^ (l ^ f) = c := by
  obtain ⟨x, rfl⟩ := r.surj c
  letI : Algebra (ZMod l) r.k := (ZMod.castHom (dvd_refl l) r.k).toAlgebra
  apply pow_of_alg
  have hint : IsIntegral ℚ_[l] (x.1 : K) := Algebra.IsIntegral.isIntegral _
  set q := minpoly ℚ_[l] (x.1 : K) with hqdef
  have hqm : q.Monic := minpoly.monic hint
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range (q.natDegree + 1)) (fun i => ‖q.coeff i‖)
    ⟨q.natDegree, by simp⟩
  have hge : 1 ≤ ‖q.coeff j‖ := by
    have := hmax q.natDegree (by simp)
    rwa [hqm.coeff_natDegree, norm_one] at this
  have hj0 : q.coeff j ≠ 0 := by
    intro h; rw [h, norm_zero] at hge; linarith
  set u := (q.coeff j)⁻¹ with hu
  have hle : ∀ i, ‖u * q.coeff i‖ ≤ 1 := by
    intro i
    rw [norm_mul, norm_inv]
    by_cases hi : i ≤ q.natDegree
    · have := hmax i (by simp; omega)
      rw [inv_mul_le_iff₀ (by linarith), mul_one]
      exact this
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := q) (n := i) (by omega), norm_zero, mul_zero]
      exact zero_le_one
  have hlift : Polynomial.C u * q ∈ Polynomial.lifts (PadicInt.Coe.ringHom (p := l)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_C_mul]
    exact ⟨⟨_, hle n⟩, rfl⟩
  obtain ⟨Q, hQ⟩ := (Polynomial.mem_lifts _).1 hlift
  have hQj : Q.coeff j = 1 := by
    have := congrArg (fun P => P.coeff j) hQ
    simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul] at this
    apply Subtype.ext
    rw [PadicInt.coe_one]
    exact this.trans (inv_mul_cancel₀ hj0)
  have hev : Polynomial.eval₂ (iZ K) x Q = 0 := by
    apply Subtype.ext
    have h2 := Polynomial.hom_eval₂ Q (iZ K) (OK l K).subtype x
    change (OK l K).subtype (Polynomial.eval₂ (iZ K) x Q) = 0
    rw [h2]
    change Polynomial.eval₂ ((algebraMap ℚ_[l] K).comp PadicInt.Coe.ringHom) (x.1 : K) Q = 0
    rw [← Polynomial.eval₂_map, hQ, ← Polynomial.aeval_def, map_mul, Polynomial.aeval_C, minpoly.aeval, mul_zero]
  refine ⟨Q.map PadicInt.toZMod, ?_, ?_⟩
  · intro h
    have := congrArg (fun P => P.coeff j) h
    simp only [Polynomial.coeff_map, hQj, map_one, Polynomial.coeff_zero] at this
    exact one_ne_zero this
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap (ZMod l) r.k).comp PadicInt.toZMod = r.ρ.comp (iZ K) :=
      RingHom.ext fun a => (rho_iZ r a).symm
    rw [hcomp, ← Polynomial.hom_eval₂, hev, map_zero]
end CrystallineSemistableComparison.Pb.G3
