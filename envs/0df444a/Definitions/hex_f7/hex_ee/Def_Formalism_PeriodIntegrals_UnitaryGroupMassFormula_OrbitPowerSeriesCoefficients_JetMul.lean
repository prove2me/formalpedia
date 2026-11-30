-- Prove2me | Definitions.hex_f7.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetMul
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetMul
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T03:46:29.553641+00:00
-- url     : https://prove2.me/theorems/f7ee5063-a653-4320-9a98-1c0559e83a9b
-- title:
--   Jet Mul
-- statement:
--   Definitions and structural lemmas for Jet Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetMul.lean

import Definitions.hex_da.hex_a6.Def_Formalism_PeriodIntegrals_OrbJetBase
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open scoped BigOperators
open Classical
namespace PI.OrbJet.OJ
section General
variable {σ K : Type*} [CommSemiring K]
def SerIn (S : Set σ) (T : MvPowerSeries σ K) : Prop :=
  ∀ ν, MvPowerSeries.coeff ν T ≠ 0 → ∀ v, ν v ≠ 0 → v ∈ S
theorem SerIn.one (S : Set σ) : SerIn S (1 : MvPowerSeries σ K) := by
  intro ν hν v hv
  rw [MvPowerSeries.coeff_one] at hν
  split_ifs at hν with h
  · subst h; simp at hv
  · exact absurd rfl hν
theorem SerIn.mul {S : Set σ} {T1 T2 : MvPowerSeries σ K} (h1 : SerIn S T1) (h2 : SerIn S T2) :
    SerIn S (T1 * T2) := by
  intro ν hν v hv
  rw [MvPowerSeries.coeff_mul] at hν
  obtain ⟨⟨x, y⟩, hxy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hν
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
  have hx : MvPowerSeries.coeff x T1 ≠ 0 := left_ne_zero_of_mul hne
  have hy : MvPowerSeries.coeff y T2 ≠ 0 := right_ne_zero_of_mul hne
  have e := congrArg (fun f => f v) hxy
  simp only [Finsupp.add_apply] at e
  by_cases h : x v = 0
  · exact h2 y hy v (by omega)
  · exact h1 x hx v h
theorem SerIn.prod {ι : Type*} (s : Finset ι) {S : Set σ} {T : ι → MvPowerSeries σ K}
    (h : ∀ i ∈ s, SerIn S (T i)) : SerIn S (∏ i ∈ s, T i) := by
  induction s using Finset.induction_on with
  | empty => simpa using SerIn.one S
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
end General
section Ultra
variable {σ K : Type*} [NormedCommRing K] [IsUltrametricDist K]
end Ultra
section Apply
variable {Lt : Type} [Fintype Lt] [DecidableEq Lt] {N0 N1 : ℕ} (l : ℕ) [Fact l.Prime]
def xzLetter : XZ Lt N0 N1 → Lt
  | Sum.inl v => v.1
  | Sum.inr v => v.1
def applyTerm (Th : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l]) (μ : XZ Lt N0 N1 →₀ ℕ) (c : ℤ) :
    MvPolynomial (Lt × ℕ × Fin N0) ℂ_[l] :=
  MvPolynomial.monomial (Finsupp.sumFinsuppEquivProdFinsupp μ).1
    (((c : ℤ) : ℂ_[l]) * ((Finsupp.sumFinsuppEquivProdFinsupp μ).2.prod fun _ n => (n.factorial : ℂ_[l])) *
      MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp μ).2 Th)
theorem applyAt0_eq_sum (Th : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l])
    (P : MvPolynomial (XZ Lt N0 N1) ℤ) :
    applyAt0 N0 N1 l Th P = ∑ μ ∈ P.support, applyTerm l Th μ (MvPolynomial.coeff μ P) := rfl
theorem applyTerm_zero (Th : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l]) (μ : XZ Lt N0 N1 →₀ ℕ) :
    applyTerm l Th μ 0 = 0 := by simp [applyTerm]
theorem applyAt0_eq_sum_of_subset (Th : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l])
    (P : MvPolynomial (XZ Lt N0 N1) ℤ) (S : Finset (XZ Lt N0 N1 →₀ ℕ)) (hS : P.support ⊆ S) :
    applyAt0 N0 N1 l Th P = ∑ μ ∈ S, applyTerm l Th μ (MvPolynomial.coeff μ P) := by
  rw [applyAt0_eq_sum]
  refine Finset.sum_subset hS fun μ _ hμ => ?_
  have : MvPolynomial.coeff μ P = 0 := by
    by_contra h; exact hμ (MvPolynomial.mem_support_iff.2 h)
  rw [this, applyTerm_zero]
theorem applyAt0_add (Th : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l]) (P Q : MvPolynomial (XZ Lt N0 N1) ℤ) :
    applyAt0 N0 N1 l Th (P + Q) = applyAt0 N0 N1 l Th P + applyAt0 N0 N1 l Th Q := by
  have h1 : P.support ⊆ P.support ∪ Q.support := Finset.subset_union_left
  have h2 : Q.support ⊆ P.support ∪ Q.support := Finset.subset_union_right
  rw [applyAt0_eq_sum_of_subset l Th _ _ MvPolynomial.support_add, applyAt0_eq_sum_of_subset l Th _ _ h1,
    applyAt0_eq_sum_of_subset l Th _ _ h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [applyTerm, MvPolynomial.coeff_add, Int.cast_add, add_mul, map_add]
def applyHom (Th : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l]) :
    MvPolynomial (XZ Lt N0 N1) ℤ →+ MvPolynomial (Lt × ℕ × Fin N0) ℂ_[l] where
  toFun := applyAt0 N0 N1 l Th
  map_zero' := by simp [applyAt0]
  map_add' := applyAt0_add l Th
end Apply
end PI.OrbJet.OJ
end


