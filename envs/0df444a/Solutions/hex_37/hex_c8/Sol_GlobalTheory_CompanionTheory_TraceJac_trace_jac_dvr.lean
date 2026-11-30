-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TraceJac.trace_jac_dvr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:03:13.479193+00:00
-- url     : https://prove2.me/submissions/645d44be-9f75-4c27-b6ae-c178b3ee2bd3

import Mathlib
import Definitions.hex_be.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGoodPoly
import Definitions.hex_92.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FaithfulIntegralClosure
import Theorems.hex_96.hex_c5.Thm_GlobalTheory_CompanionTheory_TraceJac_faithful_integralClosure
import Theorems.hex_dd.hex_89.Thm_GlobalTheory_CompanionTheory_TraceJac_trace_radical
import Theorems.hex_cf.hex_48.Thm_GlobalTheory_CompanionTheory_TraceJac_mem_prime
import Theorems.hex_5e.hex_26.Thm_GlobalTheory_CompanionTheory_TraceJac_isPID_integralClosure
import Theorems.hex_ce.hex_59.Thm_GlobalTheory_CompanionTheory_TraceJac_valuation_bounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option backward.isDefEq.respectTransparency false
namespace GlobalTheory.CompanionTheory.TraceJac
section dvr
variable {R F L : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field F] [Field L]
  [Algebra R F] [IsFractionRing R F] [Algebra F L] [Algebra R L] [IsScalarTower R F L]
  [FiniteDimensional F L] [Algebra.IsSeparable F L]
end dvr
end GlobalTheory.CompanionTheory.TraceJac
namespace GlobalTheory.CompanionTheory.TraceJac
section dvr2
variable {R F L : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field F] [Field L]
  [Algebra R F] [IsFractionRing R F] [Algebra F L] [Algebra R L] [IsScalarTower R F L]
  [FiniteDimensional F L] [Algebra.IsSeparable F L]
end dvr2
end GlobalTheory.CompanionTheory.TraceJac
namespace GlobalTheory.CompanionTheory.TraceJac
section dvr3
variable {R F L : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field F] [Field L]
  [Algebra R F] [IsFractionRing R F] [Algebra F L] [Algebra R L] [IsScalarTower R F L]
  [FiniteDimensional F L] [Algebra.IsSeparable F L]
private theorem det_rowop_lemma {n K : Type*} [Fintype n] [DecidableEq n] [CommRing K]
    (A : Matrix n n K) (j : n) (c : n → K) :
    (Matrix.of fun k l => if k = j then A k l else A k l - c k * A j l).det = A.det := by
  have key : ∀ s : Finset n, j ∉ s →
      (Matrix.of fun k l => if k ∈ s then A k l - c k * A j l else A k l).det = A.det := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      congr 1
    | insert k s hks ih =>
      intro hj
      have hjk : k ≠ j := fun h => hj (h ▸ Finset.mem_insert_self k s)
      have hjs : j ∉ s := fun h => hj (Finset.mem_insert_of_mem h)
      have heq : (Matrix.of fun k' l => if k' ∈ insert k s then A k' l - c k' * A j l else A k' l) =
          (Matrix.of fun k' l => if k' ∈ s then A k' l - c k' * A j l else A k' l).updateRow k
            ((Matrix.of fun k' l => if k' ∈ s then A k' l - c k' * A j l else A k' l) k +
              (-c k) • (Matrix.of fun k' l => if k' ∈ s then A k' l - c k' * A j l else A k' l) j) := by
        ext k' l
        by_cases hk' : k' = k
        · subst hk'
          simp [hks, hjs, sub_eq_add_neg, mul_comm]
        · simp [Matrix.updateRow_ne hk', hk']
      rw [heq, Matrix.det_updateRow_add_smul_self _ hjk, ih hjs]
  have h1 := key (Finset.univ.erase j) (Finset.notMem_erase j _)
  rw [← h1]
  congr 1
  ext k l
  by_cases hk : k = j
  · simp [hk]
  · simp [hk]
private theorem val_det_le_lemma_2 {n K Γ : Type*} [Fintype n] [DecidableEq n] [CommRing K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (A : Matrix n n K)
    (h : ∀ k l, v (A k l) ≤ 1) : v A.det ≤ 1 := by
  rw [Matrix.det_apply]
  refine v.map_sum_le (fun σ _ => ?_)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul, map_prod]
    exact Finset.prod_le_one' (fun i _ => h _ _)
  · rw [hs, Units.neg_smul, one_smul, Valuation.map_neg, map_prod]
    exact Finset.prod_le_one' (fun i _ => h _ _)
private theorem val_det_lt_lemma_3 {n K Γ : Type*} [Fintype n] [DecidableEq n] [CommRing K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (A : Matrix n n K)
    (h : ∀ k l, v (A k l) ≤ 1) (j : n) (hj : ∀ l, v (A j l) < 1) : v A.det < 1 := by
  rw [Matrix.det_eq_sum_mul_adjugate_row A j]
  refine v.map_sum_lt one_ne_zero (fun l _ => ?_)
  rw [map_mul]
  have hadj : v (A.adjugate l j) ≤ 1 := by
    rw [Matrix.adjugate_apply]
    refine val_det_le_lemma_2 v _ (fun k m => ?_)
    by_cases hk : k = j
    · subst hk
      rw [Matrix.updateRow_self]
      by_cases hm : m = l
      · subst hm
        simp
      · simp [Pi.single_apply, hm]
    · rw [Matrix.updateRow_ne hk]
      exact h k m
  exact lt_of_le_of_lt (mul_le_of_le_one_right' hadj) (hj l)
end dvr3
end GlobalTheory.CompanionTheory.TraceJac
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TraceJac
variable {R F L : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field F] [Field L]
  [Algebra R F] [IsFractionRing R F] [Algebra F L] [Algebra R L] [IsScalarTower R F L]
  [FiniteDimensional F L] [Algebra.IsSeparable F L]
open IsDedekindDomain
include F
namespace GlobalTheory.CompanionTheory.TraceJac
theorem _root_.solution {n : Type*} [Fintype n] [DecidableEq n]
    (hnat : ∀ m : ℕ, m ≠ 0 → IsUnit (m : R))
    (E : n → Derivation ℤ L L)
    (hR : ∀ k (r : R), ∃ r' : R, E k (algebraMap R L r) = algebraMap R L r')
    (π : R) (hπ : Irreducible π) (j : n) (u : Rˣ) (hj : E j (algebraMap R L π) = algebraMap R L u)
    (c : L) (hc : IsIntegral R c) (b : n → L) (hb : ∀ l, IsIntegral R (b l)) :
    ∃ r : R, algebraMap R F r = Algebra.trace F L (c * (Matrix.of fun k l => E k (b l)).det) := by
  classical
  haveI : IsDedekindDomain (integralClosure R L) :=
    IsIntegralClosure.isDedekindDomain R F L (integralClosure R L)
  haveI : IsFractionRing (integralClosure R L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension R F L (integralClosure R L)
  haveI : IsPrincipalIdealRing (integralClosure R L) := isPID_integralClosure (F := F)
  haveI := faithful_integralClosure (R := R) (F := F) (L := L)
  have hπS : algebraMap R (integralClosure R L) π ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R (integralClosure R L))).mpr hπ.ne_zero
  have hsc : ∀ r : R, algebraMap R L r = algebraMap (integralClosure R L) L (algebraMap R _ r) :=
    fun r => IsScalarTower.algebraMap_apply R (integralClosure R L) L r
  choose rk hrk using fun k => hR k π
  set α : n → L := fun k => algebraMap R L (rk k * ↑u⁻¹) with hα
  have hE'π : ∀ k, (E k - α k • E j) (algebraMap R L π) = 0 := by
    intro k
    rw [Derivation.sub_apply, Derivation.smul_apply, hrk k, hj, smul_eq_mul, hα, ← map_mul, mul_assoc,
      Units.inv_mul, mul_one, sub_self]
  have hE'R : ∀ k (r : R), ∃ r' : R, (E k - α k • E j) (algebraMap R L r) = algebraMap R L r' := by
    intro k r
    obtain ⟨r1, h1⟩ := hR k r
    obtain ⟨r2, h2⟩ := hR j r
    refine ⟨r1 - rk k * ↑u⁻¹ * r2, ?_⟩
    rw [Derivation.sub_apply, Derivation.smul_apply, h1, h2, smul_eq_mul, hα, map_sub, map_mul]
  have hE''R : ∀ r : R, ∃ r' : R, (algebraMap R L π • E j) (algebraMap R L r) = algebraMap R L r' := by
    intro r
    obtain ⟨r2, h2⟩ := hR j r
    exact ⟨π * r2, by rw [Derivation.smul_apply, h2, smul_eq_mul, map_mul]⟩
  have hvb : ∀ P : IsDedekindDomain.HeightOneSpectrum (integralClosure R L),
      (∀ k, ∀ x : integralClosure R L,
        P.valuation L ((E k - α k • E j) (algebraMap (integralClosure R L) L x)) ≤ 1) ∧
      (∀ x : integralClosure R L,
        P.valuation L ((algebraMap R L π • E j) (algebraMap (integralClosure R L) L x)) < 1) := by
    intro P
    refine ⟨fun k => ?_, ?_⟩
    · refine (valuation_bounds (F := F) hnat π hπ P (E k - α k • E j) ⊤ (fun r => ?_) (hE'R k)
        ⟨0, by rw [hE'π k, mul_zero, map_zero]⟩).1
      obtain ⟨r', hr'⟩ := hE'R k r
      exact ⟨algebraMap R _ r', Submodule.mem_top, by rw [hr', hsc]⟩
    · refine (valuation_bounds (F := F) hnat π hπ P (algebraMap R L π • E j)
        (Ideal.span {algebraMap R (integralClosure R L) π}) (fun r => ?_) hE''R
        ⟨algebraMap R _ u, ?_⟩).2 ?_
      · obtain ⟨r2, h2⟩ := hR j r
        refine ⟨algebraMap R _ π * algebraMap R _ r2,
          Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _), ?_⟩
        rw [Derivation.smul_apply, h2, smul_eq_mul, map_mul, hsc, hsc]
      · rw [Derivation.smul_apply, hj, smul_eq_mul, map_mul, hsc, hsc]
      · rw [Ideal.span_singleton_le_iff_mem]
        exact mem_prime π hπ P.asIdeal P.ne_bot
  set M : Matrix n n L := Matrix.of fun k l => E k (b l) with hM
  set M2 : Matrix n n L := (Matrix.of fun k l => if k = j then M k l else M k l - α k * M j l).updateRow j
    (algebraMap R L π • M j) with hM2
  have hdet : M2.det = algebraMap R L π * M.det := by
    rw [hM2, Matrix.det_updateRow_smul, ← det_rowop_lemma M j α]
    congr 2
    ext k l
    by_cases hk : k = j
    · subst hk
      simp
    · simp [Matrix.updateRow_ne hk]
  have hent : ∀ P : IsDedekindDomain.HeightOneSpectrum (integralClosure R L), ∀ k l,
      (k = j → P.valuation L (M2 k l) < 1) ∧ P.valuation L (M2 k l) ≤ 1 := by
    intro P k l
    have hb' : b l = algebraMap (integralClosure R L) L ⟨b l, hb l⟩ := rfl
    by_cases hk : k = j
    · subst hk
      have h1 : M2 k l = (algebraMap R L π • E k) (algebraMap (integralClosure R L) L ⟨b l, hb l⟩) := by
        rw [hM2, Matrix.updateRow_self, Derivation.smul_apply]
        rfl
      have h2 := (hvb P).2 ⟨b l, hb l⟩
      rw [← h1] at h2
      exact ⟨fun _ => h2, h2.le⟩
    · have h1 : M2 k l = (E k - α k • E j) (algebraMap (integralClosure R L) L ⟨b l, hb l⟩) := by
        rw [hM2, Matrix.updateRow_ne hk, Derivation.sub_apply, Derivation.smul_apply]
        simp [hk, hM]
      have h2 := (hvb P).1 k ⟨b l, hb l⟩
      rw [← h1] at h2
      exact ⟨fun h => absurd h hk, h2⟩
  have hw : ∀ P : IsDedekindDomain.HeightOneSpectrum (integralClosure R L),
      P.valuation L (c * M2.det) < 1 := by
    intro P
    have hcS : c = algebraMap (integralClosure R L) L ⟨c, hc⟩ := rfl
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' ?_) ?_
    · rw [hcS]
      exact P.valuation_le_one _
    · exact val_det_lt_lemma_3 (P.valuation L) M2 (fun k l => (hent P k l).2) j (fun l => (hent P j l).1 rfl)
  obtain ⟨w0, hw0⟩ : c * M2.det ∈ (algebraMap (integralClosure R L) L).range :=
    IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one L _ (fun P => (hw P).le)
  have hrad : w0 ∈ (Ideal.span {algebraMap R (integralClosure R L) π}).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro J ⟨hJ, hJp⟩
    have hJb : J ≠ ⊥ := by
      intro h0
      rw [h0] at hJ
      exact hπS ((Submodule.mem_bot _).mp (hJ (Ideal.mem_span_singleton_self _)))
    have h1 := hw ⟨J, hJp, hJb⟩
    rw [← hw0] at h1
    exact (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem ⟨J, hJp, hJb⟩ w0).mp h1
  obtain ⟨N, hN⟩ := hrad
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hN
  obtain ⟨r, hr⟩ := trace_radical (F := F) π hπ w0 z N (by rw [← hz, mul_comm])
  refine ⟨r, ?_⟩
  have hw0' : ((w0 : integralClosure R L) : L) = algebraMap R L π * (c * M.det) := by
    rw [show ((w0 : integralClosure R L) : L) = algebraMap (integralClosure R L) L w0 from rfl, hw0, hdet]
    ring
  rw [hw0', IsScalarTower.algebraMap_apply R F L, ← smul_eq_mul, ← Algebra.smul_def,
    LinearMap.map_smul, smul_eq_mul, map_mul] at hr
  have hπF : algebraMap R F π ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hπ.ne_zero
  exact mul_left_cancel₀ hπF hr
end GlobalTheory.CompanionTheory.TraceJac
