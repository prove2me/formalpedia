-- Prove2me | Definitions.hex_cb.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralWOfMulEqOne
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralWOfMulEqOne
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:22:27.475148+00:00
-- url     : https://prove2.me/theorems/cb2f1e67-09be-5c5a-9b7f-7a827c392ad1
-- title:
--   Integral WOf Mul Eq One
-- statement:
--   Definitions and structural lemmas for Integral WOf Mul Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralWOfMulEqOne.lean

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_60.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoeffRenameEquiv
import Definitions.hex_22.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralSubst
import Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPowDivFactorialLe
import Definitions.hex_d1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeOfLiesOver
import Definitions.hex_20.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DatumCurveIntegralUnitDiscModel
import Theorems.hex_3c.hex_9d.Thm_Formalism_BasicNotions_posPl_add
import Theorems.hex_f7.hex_73.Thm_Formalism_BasicNotions_posPl_mod
import Theorems.hex_35.hex_d8.Thm_Formalism_BasicNotions_posPl_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_64.hex_2b.Thm_Formalism_InvariantFactorPaths_G7_DividedPowerNorms_norm_p_lt_one
import Theorems.hex_da.hex_7a.Thm_Formalism_InvariantFactorPaths_G7_LemOne_norm_p_lt_one
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ff.hex_10.Thm_GlobalTheory_BiextInhab_algebraMap_mem_Wp
import Theorems.hex_39.hex_35.Thm_GlobalTheory_ResidueRoot_norm_p_lt_one
import Theorems.hex_68.hex_4b.Thm_GlobalTheory_UnitModel_coeff_fstP
import Theorems.hex_11.hex_14.Thm_GlobalTheory_UnitModel_coeff_sndP
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.UnitModel.coeff_fstP
attribute [local simp] GlobalTheory.UnitModel.coeff_sndP
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Classical
open GlobalTheory.IndefiniteRowSideFullHecke
namespace GlobalTheory.CompareInert
section Letters
variable (D : D7) (p : ℕ) [Fact p.Prime]
variable {D p}
def beT (N N' : ℕ) (r : Bool × HH D) (be : MvPowerSeries (ZMod (nP D p)) ℂ_[p]) :
    MvPowerSeries (TeichmullerFactorisation.Var D N N') ℂ_[p] :=
  ∑ a : Fin N, ∑ b : Fin N', MvPowerSeries.subst
    (fun s : ZMod (nP D p) => TeichmullerFactorisation.zOf D p ((TeichmullerFactorisation.letter D p r s, a, b) : TeichmullerFactorisation.Var D N N')) be
end Letters
section Rings
open Formalism.MainNotions.GL3Theta
variable {l : ℕ} [Fact l.Prime]
theorem Wp_subset_Kur {x : ℂ_[l]} (hx : x ∈ Wp l) : x ∈ Formalism.L2.Th1.CM.MaximalUnramifiedExtension l := by
  refine closure_mono (s := ((Subring.closure {ζ : ℂ_[l] | ∃ n : ℕ, 0 < n ∧ Nat.Coprime n l ∧ ζ ^ n = 1} : Subring ℂ_[l]) : Set ℂ_[l])) ?_ hx
  intro y hy
  have hle : Subring.closure {ζ : ℂ_[l] | ∃ n : ℕ, 0 < n ∧ Nat.Coprime n l ∧ ζ ^ n = 1} ≤
      (Subfield.closure {ζ : ℂ_[l] | ∃ n : ℕ, 0 < n ∧ ¬ l ∣ n ∧ ζ ^ n = 1}).toSubring := by
    refine Subring.closure_le.2 ?_
    rintro ζ ⟨n, h0, hn, h⟩
    exact Subfield.subset_closure ⟨n, h0, (Nat.Prime.coprime_iff_not_dvd Fact.out).mp (Nat.coprime_comm.mp hn), h⟩
  exact hle hy
theorem exists_pow_norm_le {K : Type*} [NormedField K] {a : K} (ha : ‖a‖ < 1) (x : K) : ∃ k : ℕ, ‖a ^ k * x‖ ≤ 1 := by
  by_cases hr : x = 0
  · exact ⟨0, by simp [hr]⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (norm_pos_iff.2 hr)) ha
  refine ⟨k, ?_⟩
  rw [norm_mul, norm_pow]
  have h0 : 0 < ‖x‖ := norm_pos_iff.2 hr
  calc ‖a‖ ^ k * ‖x‖ ≤ ‖x‖⁻¹ * ‖x‖ := by gcongr
    _ = 1 := inv_mul_cancel₀ h0.ne'
theorem algebraMap_mem_Kur (r : ℚ_[l]) : algebraMap ℚ_[l] ℂ_[l] r ∈ Formalism.L2.Th1.CM.MaximalUnramifiedExtension l := by
  have hl : ‖(l : ℚ_[l])‖ < 1 := Padic.norm_p_lt_one
  have hl0 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  obtain ⟨k, hk⟩ := exists_pow_norm_le hl r
  have h1 := Wp_subset_Kur (GlobalTheory.BiextInhab.algebraMap_mem_Wp hk)
  have h2 : algebraMap ℚ_[l] ℂ_[l] r =
      (((l : ℂ_[l]) ^ k)⁻¹) * algebraMap ℚ_[l] ℂ_[l] ((l : ℚ_[l]) ^ k * r) := by
    have hc : (l : ℂ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
    rw [map_mul, map_pow, map_natCast]
    field_simp
  rw [h2]
  exact mul_mem (inv_mem (pow_mem (natCast_mem _ l) k)) h1
def kurAlg (l : ℕ) [Fact l.Prime] : Subalgebra ℚ_[l] ℂ_[l] :=
  { (Formalism.L2.Th1.CM.MaximalUnramifiedExtension l).toSubring with
    algebraMap_mem' := algebraMap_mem_Kur }
end Rings
section Props
open Formalism.MainNotions.GL3Theta MvPowerSeries
variable {l d : ℕ} [Fact l.Prime] [NeZero d]
def twoB (d : ℕ) : ZMod d × Fin 2 ≃ ZMod d × Bool := (Equiv.refl _).prodCongr finTwoEquiv
def cobT (r : ℕ) (be : MvPowerSeries (ZMod d) ℂ_[l]) : MvPowerSeries (ZMod d × Fin 2) ℂ_[l] × MvPowerSeries (ZMod d × Fin 2) ℂ_[l] :=
  (subst (fun s : ZMod d => if s.val % 2 = r then jetLogG l d (s, 0) + jetLogG l d (s, 1) else jetLogG l d (s, (0 : Fin 2))) be,
   subst (fun s : ZMod d => jetLogG l d (s, (0 : Fin 2))) be +
    subst (fun s : ZMod d => if s.val % 2 = r then jetLogG l d (s, 1) else jetLogG l d (s, (0 : Fin 2))) be)
end Props
section Sign
open Formalism.MainNotions.GL3Theta MvPowerSeries
variable {l d : ℕ} [Fact l.Prime] [NeZero d]
end Sign
section Reps
variable (D : D7) (p : ℕ)
theorem posPl_back (z : Bool × HH D) (e : ℕ) : posPl D p (posPl D p z e) (e * (nP D p - 1)) = z := by
  have hn : 1 ≤ nP D p := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h : e + e * (nP D p - 1) = e * nP D p := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
    rw [hm]; simp; ring
  rw [posPl_add, h, ← posPl_mod, Nat.mul_mod_left, posPl_zero]
def orbSetoid : Setoid (Bool × HH D) where
  r a b := ∃ e : ℕ, posPl D p a e = b
  iseqv :=
    ⟨fun a => ⟨0, posPl_zero D p a⟩,
      fun {a b} ⟨e, h⟩ => ⟨e * (nP D p - 1), by rw [← h]; exact posPl_back D p a e⟩,
      fun {a b c} ⟨e, h⟩ ⟨f, k⟩ => ⟨e + f, by rw [← posPl_add, h, k]⟩⟩
end Reps
section Hyp
end Hyp
section Statements
variable {D : D7} {Dx : DivX D} {Tw : TwForms D}
end Statements
section Units
open MvPowerSeries
variable {D : D7} {p : ℕ} [Fact p.Prime]
end Units
section Direction
open GlobalTheory.InertCompare GlobalTheory.Proof.IdempotentLatticeSequence
variable (D : D7) {l : ℕ} [Fact l.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[l])
end Direction
section Main
variable (D : D7) {Dx : DivX D} {Tw : TwForms D}
end Main
end GlobalTheory.CompareInert


