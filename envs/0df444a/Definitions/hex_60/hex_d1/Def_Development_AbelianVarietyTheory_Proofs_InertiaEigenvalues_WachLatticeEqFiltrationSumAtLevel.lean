-- Prove2me | Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqFiltrationSumAtLevel
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqFiltrationSumAtLevel
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T15:55:06.73762+00:00
-- url     : https://prove2.me/theorems/60d1e53e-3702-5b83-af6a-183686c6d4b4
-- title:
--   Wach Lattice Eq Filtration Sum At Level
-- statement:
--   Definitions and structural lemmas for Wach Lattice Eq Filtration Sum At Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachLatticeEqFiltrationSumAtLevel.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_85.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentWachLetterBasisFiltrationStatement
import Definitions.hex_6a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachImageDeRhamPlusComponentLevelStatement
import Definitions.hex_81.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionsSpanFullLatticeStatement
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesEvaluation
import Definitions.hex_bf.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionBasisDivisibilityStatement
import Definitions.hex_2f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeGradedOfLevelLe
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_d4.hex_f6.Thm_GlobalTheory_Decompl_Near_mul
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_81.hex_4a.Thm_GlobalTheory_ExpImage_Lifts_mul
import Theorems.hex_b6.hex_88.Thm_GlobalTheory_ExpImage_Solv_mul
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.DRFil.actVdR_tmul
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
namespace GlobalTheory.NL.LatFil
section Abstract
variable {LL M R K : Type} [Field LL] [AddCommGroup M] [Module LL M] [CommRing R] [Ring K] [Module K R]
theorem conv_eq_sum (e : PowerSeries LL) (f : ℤ → M) (a : ℕ) (hf : ∀ r : ℤ, r < -(a : ℤ) → f r = 0) (q : ℕ) :
    conv e f ((q : ℤ) - a) =
      ∑ j ∈ Finset.range (q + 1), PowerSeries.coeff j e • f (((q - j : ℕ) : ℤ) - a) := by
  unfold conv
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (q + 1))]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have : j ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    congr 2
    push_cast [this]
    ring
  · intro j hj
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hc
    apply hj
    simp only
    rw [hf _ (by omega), smul_zero]
variable (Fil : ℤ → Submodule K R) (t : R) (p : M →+ R)
def Rep (a : ℕ) (f : ℤ → M) (y : R) : Prop :=
  ∃ c : ℤ, ∀ N : ℕ, y - ∑ r ∈ Finset.range N, t ^ r * p (f ((r : ℤ) - a)) ∈ Fil ((N : ℤ) - c)
variable {Fil t p}
theorem pow_mul_mem_iff (ht : ∀ a b, t * b ∈ Fil (a + 1) ↔ b ∈ Fil a) (q : ℕ) (a : ℤ) (b : R) :
    t ^ q * b ∈ Fil (a + q) ↔ b ∈ Fil a := by
  induction q with
  | zero => simp
  | succ q ih => rw [pow_succ', mul_assoc, Nat.cast_succ, ← add_assoc, ht, ih]
theorem Rep.single (anti : Antitone Fil) (exh : ∀ b, ∃ a, b ∈ Fil a)
    (ht : ∀ a b, t * b ∈ Fil (a + 1) ↔ b ∈ Fil a) (a q : ℕ) (d : M) :
    Rep Fil t p a (Pi.single ((q : ℤ) - a) d) (t ^ q * p d) := by
  obtain ⟨e, he⟩ := exh (p d)
  refine ⟨-e, fun N => ?_⟩
  have key : ∀ r : ℕ, t ^ r * p ((Pi.single ((q : ℤ) - a) d : ℤ → M) ((r : ℤ) - a)) =
      if r = q then t ^ q * p d else 0 := by
    intro r
    split_ifs with hr
    · subst hr; simp
    · rw [Pi.single_eq_of_ne (by omega)]; simp
  simp only [key, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hq
  · simp
  · rw [sub_zero]
    exact anti (by omega) ((pow_mul_mem_iff ht q e _).2 he)
theorem Rep.conv (anti : Antitone Fil) (exh : ∀ b, ∃ a, b ∈ Fil a)
    (mul : ∀ a b x y, x ∈ Fil a → y ∈ Fil b → x * y ∈ Fil (a + b))
    (ht : ∀ a b, t * b ∈ Fil (a + 1) ↔ b ∈ Fil a) (ι : LL → R) (hι : ∀ c, ι c ∈ Fil 0)
    (hp : ∀ c d, p (c • d) = ι c * p d) {e : PowerSeries LL} {ε : R}
    (he : ∀ N : ℕ, ε - ∑ k ∈ Finset.range N, ι (PowerSeries.coeff k e) * t ^ k ∈ Fil (N : ℤ))
    {a : ℕ} {f : ℤ → M} {y : R} (hf : ∀ r : ℤ, r < -(a : ℤ) → f r = 0)
    (h : Rep Fil t p a f y) : Rep Fil t p a (GlobalTheory.NL.conv e f) (ε * y) := by
  obtain ⟨c, hc⟩ := h
  have hy : y ∈ Fil (-c) := by simpa using hc 0
  refine ⟨c, fun N => ?_⟩
  have h1 := mul _ _ _ _ (he N) hy
  have h2 : ∑ k ∈ Finset.range N, ι (PowerSeries.coeff k e) * (t ^ k *
      (y - ∑ r ∈ Finset.range (N - k), t ^ r * p (f ((r : ℤ) - a)))) ∈ Fil ((N : ℤ) - c) := by
    refine sum_mem fun k hk => ?_
    have hk' : k ≤ N := (Finset.mem_range.1 hk).le
    have := mul _ _ _ _ (hι (PowerSeries.coeff k e)) ((pow_mul_mem_iff ht k _ _).2 (hc (N - k)))
    refine anti (le_of_eq ?_) this
    push_cast [hk']
    ring
  have h3 : ∑ r ∈ Finset.range N, t ^ r * p (GlobalTheory.NL.conv e f ((r : ℤ) - a)) =
      ∑ k ∈ Finset.range N, ∑ r ∈ Finset.range (N - k),
        ι (PowerSeries.coeff k e) * (t ^ k * (t ^ r * p (f ((r : ℤ) - a)))) := by
    rw [← Finset.sum_range_diag_flip]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [conv_eq_sum e f a hf, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : j ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [hp, ← mul_assoc (t ^ j), ← pow_add, Nat.add_sub_cancel' this]
    ring
  rw [← sub_eq_add_neg] at h1
  convert add_mem h1 h2 using 1
  rw [h3]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  ring
end Abstract
section Core
variable {LL M R K N : Type} [Field LL] [AddCommGroup M] [Module LL M] [CommRing R] [Ring K] [Module K R]
end Core
section Coord
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] (T : LocLat G Qp LL O) (ι : LL →ₐ[Qp] BdR)
def crd (lam : T.V →ₗ[LL] LL) : T.V ⊗[Qp] BdR →ₗ[Qp] BdR :=
  LinearMap.mul' Qp BdR ∘ₗ TensorProduct.map (ι.toLinearMap ∘ₗ lam.restrictScalars Qp) LinearMap.id
variable {n : ℕ} (bV : Module.Basis (Fin n) LL T.V)
end Coord
end GlobalTheory.NL.LatFil


