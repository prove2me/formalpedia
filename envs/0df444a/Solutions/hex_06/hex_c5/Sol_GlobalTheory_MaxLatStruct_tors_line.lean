-- Prove2me | solution 1 for GlobalTheory.MaxLatStruct.tors_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:43:35.658393+00:00
-- url     : https://prove2.me/submissions/8df3d33b-c56b-42fa-9f3a-e82c4fd6ab94

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_de.hex_9f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_UnimodUnramUnique
import Definitions.hex_91.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MaximalHermitianLatticeLocalStructureDiscriminan
import Theorems.hex_32.hex_3a.Thm_GlobalTheory_MaxLatStruct_int_of_unif
import Theorems.hex_7a.hex_30.Thm_GlobalTheory_MaxLatStruct_star_one_mem
import Theorems.hex_d7.hex_5f.Thm_GlobalTheory_MaxLatStruct_dual_left
import Theorems.hex_61.hex_c9.Thm_GlobalTheory_MaxLatStruct_mem_of_int
import Theorems.hex_32.hex_89.Thm_Formalism_HermitianLatticesTheory_locDual_alg_mem
import Theorems.hex_b6.hex_f1.Thm_Formalism_HermitianLatticesTheory_locDual_h_smul_left
import Theorems.hex_c2.hex_c8.Thm_Formalism_HermitianLatticesTheory_locDual_h_smul_right
import Theorems.hex_d3.hex_ec.Thm_Formalism_HermitianLatticesTheory_locDual_one_mul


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
    (hM : IsMaxLat h M) {P : Ideal R} (hP : P.IsMaximal) {π : R} (h1 : π ∈ P) (h2 : π ∉ P ^ 2)
    (hnorm : ∀ a b : R, a ∉ P → σ a * b = σ b * a → ∃ w, σ w * w * a + b ∈ P)
    {y z : V} (hy : y ∈ dual h M) (hPy : ∀ p ∈ P, p • y ∈ M) (hyM : y ∉ M)
    (hz : z ∈ dual h M) (hPz : ∀ p ∈ P, p • z ∈ M) : ∃ c : R, z - c • y ∈ M := by
  have hinj := IsFractionRing.injective R K
  have hπ0 : π ≠ 0 := fun h => h2 (h ▸ Submodule.zero_mem _)
  have hπK : algebraMap R K π ≠ 0 := (map_ne_zero_iff _ hinj).2 hπ0
  have hP1 : ∀ u ∈ dual h M, ∀ v : V, (∀ p ∈ P, p • v ∈ M) → ∀ p ∈ P,
      algebraMap R K p * h u v ∈ (1 : Submodule R K) := fun u hu v hv p hp => by
    rw [← locDual_h_smul_right]; exact dual_left hσ hs hu (hv p hp)
  obtain ⟨a, ha⟩ := Submodule.mem_one.1 (hP1 y hy y hPy π h1)
  have haP : a ∉ P := fun haP =>
    hyM (mem_of_int hσ hs hM hy (int_of_unif hP h1 h2 (hP1 y hy y hPy) haP ha.symm))
  obtain ⟨b, hb⟩ := Submodule.mem_one.1 (hP1 y hy z hPz π h1)
  obtain ⟨i, p, hp, hip⟩ := hP.exists_inv haP
  set z' := z - (b * i) • y with hz'def
  have hz' : z' ∈ dual h M := Submodule.sub_mem _ hz (Submodule.smul_mem _ _ hy)
  have hPz' : ∀ p ∈ P, p • z' ∈ M := fun p hp => by
    rw [hz'def, smul_sub, smul_comm]
    exact M.sub_mem (hPz p hp) (M.smul_mem _ (hPy p hp))
  have hyz' : h y z' ∈ (1 : Submodule R K) := by
    refine int_of_unif hP h1 h2 (hP1 y hy z' hPz') (P.mul_mem_left b hp) ?_
    rw [hz'def, map_sub, locDual_h_smul_right, mul_sub, mul_left_comm, ← ha, ← hb, ← map_mul, ← map_sub]
    congr 1
    linear_combination (-b) * hip
  obtain ⟨d, hd⟩ := Submodule.mem_one.1 (hP1 z' hz' z' hPz' π h1)
  have hyy : star (h y y) = h y y := hs.eq y y
  have hzz : star (h z' z') = h z' z' := hs.eq z' z'
  obtain ⟨w, hw⟩ := hnorm a d haP (hinj (by
    rw [map_mul, map_mul, hσ, hσ, ha, hd, star_mul, star_mul, hyy, hzz]; ring))
  have hv : w • y + z' ∈ M := by
    apply mem_of_int hσ hs hM (Submodule.add_mem _ (Submodule.smul_mem _ _ hy) hz')
    have e : h (w • y + z') (w • y + z') =
        (algebraMap R K (σ w * w) * h y y + h z' z') +
          (algebraMap R K (σ w) * h y z' + algebraMap R K w * star (h y z')) := by
      have : star (h y z') = h z' y := hs.eq y z'
      rw [map_add h, LinearMap.add_apply, map_add, map_add, locDual_h_smul_left, locDual_h_smul_left,
        locDual_h_smul_right, locDual_h_smul_right, map_mul, hσ, this]
      ring
    rw [e]
    refine Submodule.add_mem _ ?_ (Submodule.add_mem _ (locDual_one_mul (locDual_alg_mem _) hyz')
      (locDual_one_mul (locDual_alg_mem _) (star_one_mem hσ hyz')))
    refine int_of_unif hP h1 h2 (fun p hp => ?_) hw ?_
    · rw [mul_add, mul_left_comm]
      exact Submodule.add_mem _ (locDual_one_mul (locDual_alg_mem _) (hP1 y hy y hPy p hp))
        (hP1 z' hz' z' hPz' p hp)
    · rw [map_add, map_mul _ _ a, ha, hd]; ring
  have hwP : w ∈ P := by
    have h3 := dual_left hσ hs hy hv
    rw [map_add, locDual_h_smul_right] at h3
    obtain ⟨r, hr⟩ := Submodule.mem_one.1 (Submodule.sub_mem _ h3 hyz')
    have : w * a = π * r := hinj (by rw [map_mul, map_mul, ha, hr]; ring)
    have h4 : w * a ∈ P := this ▸ P.mul_mem_right r h1
    exact (hP.isPrime.mem_or_mem h4).resolve_right haP
  refine ⟨b * i, ?_⟩
  have := M.sub_mem hv (hPy w hwP)
  rwa [add_sub_cancel_left] at this
end GlobalTheory.MaxLatStruct
