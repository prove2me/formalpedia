-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatOKElem.exists_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:38:33.926651+00:00
-- url     : https://prove2.me/submissions/bd758e54-5126-4cb9-b9a3-95975603cbd9

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_9a.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegerMemLatticeSubBound
import Theorems.hex_13.hex_82.Thm_GlobalTheory_CompanionTheory_LatOKElem_exists_poly
import Theorems.hex_cf.hex_76.Thm_GlobalTheory_CompanionTheory_LatOKElem_theta_eval
import Theorems.hex_8d.hex_57.Thm_GlobalTheory_CompanionTheory_TensOne_hv
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_19.hex_c7.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_surjective_fontaineTheta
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
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatOKElem
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.LatOKElem
theorem _root_.solution (xa : PadicAlgCl l) (hx : ‖xa‖ ≤ 1) :
    ∃ (E₀ : ℤ_[l][X]) (a v w e : Ainf l) (c : ℕ),
      aeval xa (E₀.map (PadicInt.Coe.ringHom (p := l))) = 0 ∧
      ((theta0 l a : OC l) : ℂ_[l]) = (xa : ℂ_[l]) ∧
      (E₀.map (IsPerfectoidField.padicIntToWitt (K := ℂ_[l]) l)).eval a = xi0 l * e ∧
      (E₀.map (IsPerfectoidField.padicIntToWitt (K := ℂ_[l]) l)).derivative.eval a * v =
        (l : Ainf l) ^ c + xi0 l * w := by
  obtain ⟨E₀, h0, h1⟩ := exists_poly l xa hx
  have hmem : (xa : ℂ_[l]) ∈ normInteger ℂ_[l] := by
    rw [mem_normInteger, PadicComplex.norm_extends]; exact hx
  obtain ⟨a, ha⟩ := IsPerfectoidField.surjective_fontaineTheta (K := ℂ_[l]) l ⟨_, hmem⟩
  have ha' : ((theta0 l a : OC l) : ℂ_[l]) = (xa : ℂ_[l]) := congrArg Subtype.val ha
  set E := E₀.map (IsPerfectoidField.padicIntToWitt (K := ℂ_[l]) l) with hE

  have hker : E.eval a ∈ RingHom.ker (theta0 l) := by
    rw [RingHom.mem_ker]
    apply Subtype.ext
    rw [hE, theta_eval l E₀ a xa ha', h0]
    rfl
  rw [ker_theta0] at hker
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton.1 hker

  have hd : ((theta0 l (E.derivative.eval a) : OC l) : ℂ_[l]) =
      ((aeval xa (E₀.map (PadicInt.Coe.ringHom (p := l))).derivative : PadicAlgCl l) : ℂ_[l]) := by
    rw [hE, Polynomial.derivative_map, theta_eval l _ a xa ha', Polynomial.derivative_map]
  have hs : ((theta0 l (E.derivative.eval a) : OC l) : ℂ_[l]) ≠ 0 := by
    rw [hd]
    intro h
    apply h1
    have h2 := congrArg norm h
    rw [PadicComplex.norm_extends, norm_zero] at h2
    exact norm_eq_zero.1 h2
  have hl1 : ‖(l : ℂ_[l])‖ < 1 := by
    have h2 : (l : ℂ_[l]) = algebraMap ℚ_[l] ℂ_[l] (l : ℚ_[l]) := (map_natCast _ l).symm
    rw [h2, norm_algebraMap']
    exact Padic.norm_p_lt_one
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hs) hl1
  set s : ℂ_[l] := ((theta0 l (E.derivative.eval a) : OC l) : ℂ_[l]) with hsdef
  have hmem2 : (l : ℂ_[l]) ^ c / s ∈ normInteger ℂ_[l] := by
    rw [mem_normInteger, norm_div, norm_pow]
    exact (div_lt_one (norm_pos_iff.2 hs)).2 hc |>.le
  obtain ⟨v, hv⟩ := IsPerfectoidField.surjective_fontaineTheta (K := ℂ_[l]) l ⟨_, hmem2⟩
  have hv' : ((theta0 l v : OC l) : ℂ_[l]) = (l : ℂ_[l]) ^ c / s := congrArg Subtype.val hv
  have hker2 : E.derivative.eval a * v - (l : Ainf l) ^ c ∈ RingHom.ker (theta0 l) := by
    rw [RingHom.mem_ker]
    apply Subtype.ext
    have h3 : ((theta0 l (E.derivative.eval a * v - (l : Ainf l) ^ c) : OC l) : ℂ_[l]) =
        s * ((theta0 l v : OC l) : ℂ_[l]) - (l : ℂ_[l]) ^ c := by
      rw [map_sub, map_mul, map_pow, map_natCast]
      simp [hsdef]
    rw [h3, hv', mul_div_cancel₀ _ hs, sub_self]
    rfl
  rw [ker_theta0] at hker2
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 hker2
  exact ⟨E₀, a, v, w, e, c, h0, ha', he, by rw [← hw]; ring⟩
end GlobalTheory.CompanionTheory.LatOKElem
