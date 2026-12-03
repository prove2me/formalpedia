-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.exists_coeffSum_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:05:20.863847+00:00
-- url     : https://prove2.me/submissions/e8d34597-9d7d-430a-89c7-4ce9cfbd040c

import Mathlib
import Definitions.hex_51.hex_eb.Def_GroundTheory_AutomorphicForms_CuspidalSplittingCoeff
import Definitions.hex_bd.hex_39.Def_GroundTheory_AutomorphicForms_CuspidalSplittingPositivity
import Theorems.hex_7d.hex_1d.Thm_GroundTheory_Automorphic_Parabolic_continuous_scalarDet
import Theorems.hex_1d.hex_a5.Thm_GroundTheory_Automorphic_Parabolic_normChar_pos
import Theorems.hex_f1.hex_d9.Thm_GroundTheory_Automorphic_Parabolic_normChar_inv_mul
import Theorems.hex_90.hex_a8.Thm_GroundTheory_Automorphic_Parabolic_normChar_eq_one
import Theorems.hex_04.hex_b7.Thm_GroundTheory_Automorphic_Parabolic_twVec_mul_center
import Theorems.hex_2a.hex_a5.Thm_GroundTheory_Automorphic_Parabolic_twVec_mul_of_mem
import Theorems.hex_b3.hex_47.Thm_GroundTheory_Automorphic_Parabolic_twVec_mul
import Theorems.hex_69.hex_6b.Thm_GroundTheory_Automorphic_Parabolic_twVec_one
import Theorems.hex_c0.hex_e6.Thm_GroundTheory_Automorphic_Parabolic_conj_mul_self_unit
import Theorems.hex_b7.hex_ce.Thm_GroundTheory_Automorphic_Parabolic_quotSum_ofReal
import Theorems.hex_3a.hex_5d.Thm_GroundTheory_Automorphic_Parabolic_finite_support_normSq_twVec
import Theorems.hex_db.hex_77.Thm_GroundTheory_Automorphic_Parabolic_apply_eq_zero_of_quotSum_normSq
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_62.hex_ba.Thm_GroundTheory_Automorphic_Parabolic_isCompactModCenter_matrixCoeff
import Theorems.hex_f9.hex_4f.Thm_GroundTheory_Automorphic_Parabolic_quotSum_congr
import Theorems.hex_06.hex_91.Thm_GroundTheory_Automorphic_Parabolic_quotSum_def
import Theorems.hex_d1.hex_2c.Thm_GroundTheory_Automorphic_Parabolic_quotSum_mul_left
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_df.hex_fe.Thm_GroundTheory_Automorphic_exists_ne_zero_of_isIrreducible
import Theorems.hex_ea.hex_82.Thm_GroundTheory_Automorphic_exists_openSubgroup_isCompact_subset
import Theorems.hex_b3.hex_fa.Thm_GroundTheory_Automorphic_fixedProj_apply_act
import Theorems.hex_e0.hex_22.Thm_GroundTheory_Automorphic_fixedProj_apply_of_mem
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Function Topology ComplexConjugate
open scoped Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {V : Type*} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (GL (Fin n) F) V} {ω : GL (Fin n) F → ℂ} [π.IsIrreducible]
    (hπ : IsSmooth π) (hsc : IsSupercuspidal π) (hωπ : HasCentralChar π ω) :
    ∃ K : Subgroup (GL (Fin n) F), IsCompact (K : Set (GL (Fin n) F)) ∧
      IsOpen (K : Set (GL (Fin n) F)) ∧ ∃ f : Module.Dual ℂ V, (∀ k ∈ K, ∀ x, f (π k x) = f x) ∧
        ∃ v ∈ fixedVectors π K, ∃ w, coeffSum π π K f v w ≠ 0 := by
  classical
  obtain ⟨v, hv0⟩ := exists_ne_zero_of_isIrreducible (ρ := π)
  have h1 : (stabilizerOf π v : Set (GL (Fin n) F)) ∈ 𝓝 (1 : GL (Fin n) F) :=
    (hπ v).mem_nhds (one_mem _)
  have hU : (stabilizerOf π v : Set (GL (Fin n) F)) ∩
      scalarDet ⁻¹' (stabilizerOf π v : Set (GL (Fin n) F)) ∈ 𝓝 (1 : GL (Fin n) F) :=
    Filter.inter_mem h1 (continuous_scalarDet.continuousAt.preimage_mem_nhds (by rwa [map_one]))
  obtain ⟨K', hKc, hKU⟩ := exists_openSubgroup_isCompact_subset hU
  let K : Subgroup (GL (Fin n) F) := K'
  have hKo : IsOpen (K : Set (GL (Fin n) F)) := K'.isOpen
  have hKc' : IsCompact (K : Set (GL (Fin n) F)) := hKc
  have hvK : v ∈ fixedVectors π K := fun k hk => (hKU hk).1
  have hθK : ∀ k ∈ K, normChar ω k = 1 := fun k hk => normChar_eq_one hωπ hv0 (hKU hk).2
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : Module.Dual ℂ V, f₀ v ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 ((Module.forall_dual_apply_eq_zero_iff ℂ v).1 h)
  let f : Module.Dual ℂ V := f₀ ∘ₗ (fixedVectors π K).subtype ∘ₗ fixedProj π hπ hKc' hKo
  have hf : ∀ k ∈ K, ∀ x, f (π k x) = f x := fun k hk x => by
    simp only [f, LinearMap.comp_apply, fixedProj_apply_act hπ hKc' hKo hk]
  have hfv : f v = f₀ v := by
    simp only [f, LinearMap.comp_apply, fixedProj_apply_of_mem hπ hKc' hKo hvK,
      Submodule.subtype_apply]
  have hfs := mem_smoothVectors_dual_of_inv hKo hf

  let P : GL (Fin n) F → V := twVec π ω v
  let S : GL (Fin n) F → V := fun g => conj (f (P g)) • P g
  have hSfin : HasFiniteSupport fun q : GL (Fin n) F ⧸ centerSup K => S q.out :=
    finite_support_centerSup (Φ := S) hKo (isCompactModCenter_matrixCoeff hπ hsc v hfs)
      fun g h0 => by
        change f (π g v) = 0 at h0
        simp [S, P, twVec, h0]
  have hSinv : ∀ g, ∀ h ∈ centerSup K, S (g * h) = S g := by
    refine rightInv_centerSup (Φ := S) (fun g z hz => ?_) (fun g k hk => ?_)
    · simp only [S, P]
      rw [twVec_mul_center hωπ hv0 v g hz, map_smul, smul_eq_mul, map_mul, smul_smul]
      congr 1
      linear_combination conj (f (twVec π ω v g)) * conj_mul_self_unit hωπ hv0 hz
    · simp only [S, P]
      rw [twVec_mul_of_mem hωπ hv0 hvK hθK g hk]
  have hPk : ∀ k ∈ K, ∀ g, P (k * g) = π k (P g) := fun k hk g => by
    simp only [P]
    rw [twVec_mul hωπ hv0 v k g, hθK k hk, Complex.ofReal_one, inv_one, one_smul]
  let v' : V := quotSum (centerSup K) S
  have hv'K : v' ∈ fixedVectors π K := by
    intro k hk
    have hSk : ∀ g, π k (S g) = S (k * g) := fun g => by
      simp only [S]
      rw [hPk k hk, hf k hk, map_smul]
    calc π k v' = quotSum (centerSup K) fun g => π k (S g) :=
          linearMap_finsum (π k) hSfin
      _ = quotSum (centerSup K) fun g => S (k * g) := quotSum_congr hSk
      _ = v' := quotSum_mul_left hSinv k

  have hΨinv : ∀ a, ∀ g, ∀ h ∈ centerSup K,
      conj (f (P (g * h))) * f (P (a * (g * h))) = conj (f (P g)) * f (P (a * g)) := by
    intro a
    refine rightInv_centerSup (Φ := fun g => conj (f (P g)) * f (P (a * g)))
      (fun g z hz => ?_) (fun g k hk => ?_)
    · simp only [P]
      rw [← mul_assoc, twVec_mul_center hωπ hv0 v g hz, twVec_mul_center hωπ hv0 v (a * g) hz,
        f.map_smul, f.map_smul, smul_eq_mul, smul_eq_mul, map_mul]
      linear_combination conj (f (twVec π ω v g)) * f (twVec π ω v (a * g)) *
        conj_mul_self_unit hωπ hv0 hz
    · simp only [P]
      rw [← mul_assoc, twVec_mul_of_mem hωπ hv0 hvK hθK g hk,
        twVec_mul_of_mem hωπ hv0 hvK hθK (a * g) hk]
  have hΨfin : ∀ a, HasFiniteSupport fun q : GL (Fin n) F ⧸ centerSup K =>
      conj (f (P q.out)) * f (P (a * q.out)) := fun a =>
    finite_support_centerSup (Φ := fun g => conj (f (P g)) * f (P (a * g))) hKo
      (isCompactModCenter_matrixCoeff hπ hsc v hfs) fun g h0 => by
        change f (π g v) = 0 at h0
        simp [P, twVec, h0]

  let k' : GL (Fin n) F → ℂ := fun x => f (twVec π ω v' x)
  have hk'eq : ∀ x, k' x = quotSum (centerSup K) fun g => conj (f (P g)) * f (P (x * g)) := by
    intro x
    let L : V →ₗ[ℂ] ℂ := ((normChar ω x : ℂ)⁻¹) • (f ∘ₗ π x)
    have hL : ∀ y, L y = f (((normChar ω x : ℂ)⁻¹) • π x y) := fun y => by
      simp [L]
    calc k' x = L v' := (hL v').symm
      _ = quotSum (centerSup K) fun g => L (S g) := linearMap_finsum L hSfin
      _ = _ := quotSum_congr fun g => by
          simp only [hL, S, P]
          rw [twVec_mul hωπ hv0 v x g]
          simp only [map_smul, smul_eq_mul]
          ring
  have hk'conj : ∀ x, conj (k' x⁻¹) = k' x := by
    intro x
    rw [hk'eq, hk'eq, ← quotSum_mul_left (Φ := fun g => conj (f (P g)) * f (P (x * g)))
      (hΨinv x) x⁻¹, quotSum_def, quotSum_def,
      map_finsum (starRingEnd ℂ) (hΨfin x⁻¹)]
    refine finsum_congr fun q => ?_
    simp only [map_mul, Complex.conj_conj, mul_inv_cancel_left]
    ring
  have hfk : ∀ g, f (π g v') = (normChar ω g : ℂ) * k' g := fun g => by
    have hθ : (normChar ω g : ℂ) ≠ 0 := by exact_mod_cast (normChar_pos hωπ hv0 g).ne'
    simp only [k', twVec, map_smul, smul_eq_mul]
    field_simp
  refine ⟨K, hKc', hKo, f, hf, v', hv'K, v', fun hzero => hf₀ ?_⟩

  have hsum : quotSum (centerSup K) (fun g => f (π g⁻¹ v') * f (π g v')) = 0 := by
    have h2 := congrArg f hzero
    rw [map_zero] at h2
    unfold coeffSum at h2
    rw [quotSum_def, linearMap_finsum f (finite_support_coeffSum hπ hsc hKo hf v')] at h2
    rw [quotSum_def]
    simpa only [map_smul, smul_eq_mul] using h2
  have hterm : ∀ g, f (π g⁻¹ v') * f (π g v') = ((‖k' g‖ ^ 2 : ℝ) : ℂ) := fun g => by
    rw [hfk, hfk, ← hk'conj g⁻¹, inv_inv]
    have h2 : (normChar ω g⁻¹ : ℂ) * (normChar ω g : ℂ) = 1 := by
      exact_mod_cast normChar_inv_mul hωπ hv0 g
    rw [Complex.ofReal_pow, ← Complex.conj_mul']
    linear_combination (conj (k' g) * k' g) * h2
  have hk'0 : f v' = 0 := by
    refine apply_eq_zero_of_quotSum_normSq hπ hsc hωπ hv0 hKo hf hv'K hθK ?_
    rw [quotSum_congr hterm, quotSum_ofReal (finite_support_normSq_twVec (ω := ω) hπ hsc hKo hf v')]
      at hsum
    exact_mod_cast hsum

  have hk'1 : f v' = ((quotSum (centerSup K) fun g => ‖f (twVec π ω v g)‖ ^ 2 : ℝ) : ℂ) := by
    have h2 := hk'eq 1
    simp only [k', twVec_one hωπ hv0, one_mul] at h2
    rw [h2, ← quotSum_ofReal (finite_support_normSq_twVec (ω := ω) hπ hsc hKo hf v)]
    refine quotSum_congr fun g => ?_
    rw [Complex.ofReal_pow, ← Complex.conj_mul']
  rw [← hfv]
  refine apply_eq_zero_of_quotSum_normSq hπ hsc hωπ hv0 hKo hf hvK hθK ?_
  rw [hk'1] at hk'0
  exact_mod_cast hk'0
end GroundTheory.Automorphic.Parabolic
