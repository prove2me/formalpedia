-- Prove2me | Definitions.hex_81.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisTaylorSeriesCanonicalOddThetaAll
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisTaylorSeriesCanonicalOddThetaAll
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T09:29:08.643817+00:00
-- url     : https://prove2.me/theorems/8161ccfe-0ad0-451a-ae09-f6e3cdefd667
-- title:
--   Galois Taylor Series Canonical Odd Theta All
-- statement:
--   Definitions and structural lemmas for Galois Taylor Series Canonical Odd Theta All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisTaylorSeriesCanonicalOddThetaAll.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_11.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsMulEqPolynomialWeierstrassP
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Topology
open Filter
noncomputable section
namespace GlobalTheory.SigmaConj
section Formal
open PowerSeries
variable {R S : Type} [CommRing R] [CommRing S]
def wSer (s : R) (A : R⟦X⟧) : R⟦X⟧ :=
  d⁄dX R A ^ 2 - A * d⁄dX R (d⁄dX R A) - C s * A ^ 2
def OdeSer (s a b : R) (A : R⟦X⟧) : Prop :=
  (d⁄dX R (wSer s A) * A - 2 * wSer s A * d⁄dX R A) ^ 2 =
    4 * wSer s A ^ 3 - C a * wSer s A * A ^ 4 - C b * A ^ 6
def homSer (m : ℕ) (q : ℕ → R) (s : R) (A : R⟦X⟧) : R⟦X⟧ :=
  ∑ k ∈ Finset.range (m + 1), C (q k) * (wSer s A ^ k * A ^ (2 * (m - k)))
def EndSer (α : R) (N m : ℕ) (q : ℕ → R) (s : R) (A : R⟦X⟧) : Prop :=
  rescale α A ^ 2 * A ^ (2 * m) = A ^ (2 * N) * homSer m q s A
lemma map_deriv (φ : R →+* S) (A : R⟦X⟧) : map φ (d⁄dX R A) = d⁄dX S (map φ A) := by
  ext n; simp [coeff_derivative]
lemma map_rescale (φ : R →+* S) (α : R) (A : R⟦X⟧) :
    map φ (rescale α A) = rescale (φ α) (map φ A) := by
  ext n; simp [coeff_rescale]
lemma map_wSer (φ : R →+* S) (s : R) (A : R⟦X⟧) : map φ (wSer s A) = wSer (φ s) (map φ A) := by
  simp [wSer, map_deriv]
lemma OdeSer.map (φ : R →+* S) {s a b : R} {A : R⟦X⟧} (h : OdeSer s a b A) :
    OdeSer (φ s) (φ a) (φ b) (map φ A) := by
  have := congrArg (PowerSeries.map φ) h
  simpa [OdeSer, map_deriv, map_wSer, map_ofNat] using this
lemma EndSer.map (φ : R →+* S) {α s : R} {N m : ℕ} {q : ℕ → R} {A : R⟦X⟧}
    (h : EndSer α N m q s A) : EndSer (φ α) N m (fun k => φ (q k)) (φ s) (map φ A) := by
  have := congrArg (PowerSeries.map φ) h
  simpa [EndSer, homSer, map_rescale, map_wSer] using this
end Formal
section Taylor
open PowerSeries
def Ent : Subring (ℂ → ℂ) where
  carrier := {f | Differentiable ℂ f}
  mul_mem' := fun hf hg => hf.mul hg
  one_mem' := differentiable_const 1
  add_mem' := fun hf hg => hf.add hg
  zero_mem' := differentiable_const 0
  neg_mem' := fun hf => hf.neg
lemma Ent.diff (f : Ent) : Differentiable ℂ f.1 := f.2
lemma Ent.contDiff (f : Ent) (n : ℕ) : ContDiff ℂ n f.1 := (Ent.diff f).contDiff
def dE (f : Ent) : Ent :=
  ⟨deriv f.1, differentiableOn_univ.1 ((Ent.diff f).differentiableOn.deriv isOpen_univ)⟩
def cE (c : ℂ) : Ent := ⟨fun _ => c, differentiable_const c⟩
def sE (α : ℂ) (f : Ent) : Ent :=
  ⟨fun z => f.1 (α * z), (Ent.diff f).comp (differentiable_id.const_mul α)⟩
def tay : Ent →+* ℂ⟦X⟧ where
  toFun f := PowerSeries.mk (coef1 f.1)
  map_zero' := by ext n; simp [coef1]
  map_one' := by
    ext n
    cases n with
    | zero => simp [coef1]
    | succ n =>
      have : ((1 : Ent) : ℂ → ℂ) = fun _ => 1 := rfl
      rw [coeff_mk, coef1, this, iteratedDeriv_const]
      simp [coeff_one]
  map_add' f g := by
    ext n
    simp only [coeff_mk, map_add, coef1, Subring.coe_add]
    rw [iteratedDeriv_add (Ent.contDiff f n).contDiffAt (Ent.contDiff g n).contDiffAt, add_div]
  map_mul' f g := by
    ext n
    simp only [coeff_mk, coeff_mul, coef1, Subring.coe_mul]
    rw [iteratedDeriv_mul (Ent.contDiff f n).contDiffAt (Ent.contDiff g n).contDiffAt,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have h1 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have h2 : ((n - k).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - k).factorial_ne_zero
    have h3 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    rw [Nat.cast_choose ℂ hk']
    field_simp
def wE (s : ℂ) (f : Ent) : Ent := dE f ^ 2 - f * dE (dE f) - cE s * f ^ 2
def twist (c : ℂ) (f : Ent) : Ent :=
  ⟨fun z => f.1 z * Complex.exp (c * z ^ 2), by
    have := Ent.diff f
    change Differentiable ℂ _
    fun_prop⟩
end Taylor
section Lattice
variable (L : PeriodPair)
variable {L} {f : ℂ → ℂ} {k α : ℂ} {N : ℕ}
end Lattice
end GlobalTheory.SigmaConj


