-- Prove2me | solution 1 for GlobalTheory.MaxLatStruct.local_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:43:32.656995+00:00
-- url     : https://prove2.me/submissions/b232a424-1946-47f1-b41f-5a81e665fd91

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_de.hex_9f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_UnimodUnramUnique
import Definitions.hex_91.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MaximalHermitianLatticeLocalStructureDiscriminan
import Theorems.hex_32.hex_3a.Thm_GlobalTheory_MaxLatStruct_int_of_unif
import Theorems.hex_d7.hex_5f.Thm_GlobalTheory_MaxLatStruct_dual_left
import Theorems.hex_61.hex_c9.Thm_GlobalTheory_MaxLatStruct_mem_of_int
import Theorems.hex_60.hex_1b.Thm_GlobalTheory_MaxLatStruct_conj_mem
import Theorems.hex_c8.hex_0a.Thm_Formalism_HermitianLatticesTheory_locBasic_hcompl_not_mem
import Theorems.hex_7d.hex_06.Thm_Formalism_HermitianLatticesTheory_locBasic_mem_hcompl
import Theorems.hex_ea.hex_a3.Thm_Formalism_HermitianLatticesTheory_locBasic_mem_locS
import Theorems.hex_32.hex_89.Thm_Formalism_HermitianLatticesTheory_locDual_alg_mem
import Theorems.hex_b6.hex_f1.Thm_Formalism_HermitianLatticesTheory_locDual_h_smul_left
import Theorems.hex_c2.hex_c8.Thm_Formalism_HermitianLatticesTheory_locDual_h_smul_right
import Theorems.hex_ae.hex_09.Thm_Formalism_HermitianLatticesTheory_locDual_mem_locR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.MaxLatStruct
variable {R K V : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [StarRing K] [Algebra R K]
  [IsFractionRing R K] [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {M : Submodule R V} {σ : R →+* R}
namespace GlobalTheory.MaxLatStruct
theorem _root_.solution (hσ : ∀ r, algebraMap R K (σ r) = star (algebraMap R K r)) (hs : h.IsSymm)
    (hM : IsMaxLat h M) {P : Ideal R} (hP : P.IsMaximal) (hin : ∀ r, σ r ∈ P ↔ r ∈ P)
    {π : R} (h1 : π ∈ P) (h2 : π ∉ P ^ 2) {y : V} (hy : y ∈ dual h M) (hPy : ∀ p ∈ P, p • y ∈ M) (hyM : y ∉ M)
    (hgen : ∀ z ∈ dual h M, ∃ s ∉ P, ∃ c : R, s • z - c • y ∈ M) :
    ∃ x ∈ M, (∃ a : R, algebraMap R K a = h x x ∧ a ∈ P ∧ a ∉ P ^ 2) ∧
      ∀ z ∈ loc (K := K) P (dual h M), ∃ c ∈ locR (K := K) P, z - (c * (h x x)⁻¹) • x ∈ loc (K := K) P M := by
  have hinj := IsFractionRing.injective R K
  have hσσ : ∀ r, σ (σ r) = r := fun r => hinj (by rw [hσ, hσ, star_star])
  have hπ0 : π ≠ 0 := fun h => h2 (h ▸ Submodule.zero_mem _)
  have hπK : algebraMap R K π ≠ 0 := (map_ne_zero_iff _ hinj).2 hπ0
  have hP0 : P ≠ ⊥ := fun e => hπ0 (by rwa [e] at h1)
  have hP1 : ∀ p ∈ P, algebraMap R K p * h y y ∈ (1 : Submodule R K) := fun p hp => by
    rw [← locDual_h_smul_right]; exact dual_left hσ hs hy (hPy p hp)
  have hyy : h y y ∉ (1 : Submodule R K) := fun e => hyM (mem_of_int hσ hs hM hy e)
  have hyy0 : h y y ≠ 0 := fun e => hyy (e ▸ Submodule.zero_mem _)
  obtain ⟨a, ha⟩ := Submodule.mem_one.1 (hP1 _ ((hin π).2 h1))
  have hσπ2 : σ π ∉ P ^ 2 := by
    intro hm
    apply h2
    have hle : P.map σ ≤ P := Ideal.map_le_iff_le_comap.2 fun r hr => (hin r).2 hr
    have h3 := Ideal.mem_map_of_mem σ hm
    rw [hσσ, Ideal.map_pow] at h3
    exact Ideal.pow_right_mono hle 2 h3
  have haP : a ∉ P := fun haP => hyy (int_of_unif hP ((hin π).2 h1) hσπ2 hP1 haP ha.symm)
  have hxx : h (π • y) (π • y) = algebraMap R K π * algebraMap R K a := by
    rw [locDual_h_smul_left, locDual_h_smul_right, ha, hσ]; ring
  refine ⟨π • y, hPy π h1, ⟨π * a, by rw [hxx, map_mul], P.mul_mem_right a h1, fun hm => ?_⟩, ?_⟩
  · have := hP.isPrime
    exact (Ideal.IsPrime.mem_pow_mul P hm).elim h2 haP
  · intro z hz
    obtain ⟨t, ht, htz⟩ := locBasic_mem_locS.1 hz
    obtain ⟨s, hs1, c, hc⟩ := hgen _ htz
    have hst : s * t ∈ hcompl (K := K) P :=
      mul_mem (locBasic_mem_hcompl P s hs1 (by rw [conj_mem hσ, hin]; exact hs1)) ht
    have := hP.isPrime
    have hst0 : algebraMap R K (s * t) ≠ 0 := (map_ne_zero_iff _ hinj).2 fun e =>
      locBasic_hcompl_not_mem (K := K) P _ hst (e ▸ P.zero_mem)
    have ha0 : algebraMap R K a ≠ 0 := (map_ne_zero_iff _ hinj).2 fun e => haP (e ▸ P.zero_mem)
    refine ⟨algebraMap R K (c * a) / algebraMap R K (s * t), (locDual_mem_locR P _).2 ⟨s * t, hst, ?_⟩,
      locBasic_mem_locS.2 ⟨s * t, hst, ?_⟩⟩
    · rw [mul_div_cancel₀ _ hst0]; exact locDual_alg_mem _
    · have e : (s * t) • ((algebraMap R K (c * a) / algebraMap R K (s * t) * (h (π • y) (π • y))⁻¹) • π • y)
          = c • y := by
        rw [hxx, ← algebraMap_smul K π y, ← algebraMap_smul K c y, smul_smul,
          ← algebraMap_smul K (s * t), smul_smul, map_mul _ c a]
        congr 1
        field_simp
      rw [smul_sub, e, mul_smul]
      exact hc
end GlobalTheory.MaxLatStruct
