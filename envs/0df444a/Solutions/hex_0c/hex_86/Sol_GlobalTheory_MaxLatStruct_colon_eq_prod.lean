-- Prove2me | solution 1 for GlobalTheory.MaxLatStruct.colon_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:10:32.528573+00:00
-- url     : https://prove2.me/submissions/186152ba-d864-4911-975a-3b63a3abbf68

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_de.hex_9f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_UnimodUnramUnique
import Definitions.hex_91.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MaximalHermitianLatticeLocalStructureDiscriminan
import Theorems.hex_b0.hex_0a.Thm_GlobalTheory_MaxLatStruct_mem_of_local
import Theorems.hex_b5.hex_13.Thm_GlobalTheory_MaxLatStruct_exists_tors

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
    (hM : IsMaxLat h M) (hJ : M.colon (dual h M : Set V) ≠ ⊥) (T : Finset (Ideal R))
    (hT : ∀ P, P ∈ T ↔ P.IsMaximal ∧ M.colon (dual h M : Set V) ≤ P) :
    M.colon (dual h M : Set V) = ∏ P ∈ T, P := by
  apply le_antisymm
  · rw [← Ideal.dvd_iff_le]
    refine Finset.prod_primes_dvd _ (fun P hP => ?_) (fun P hP => Ideal.dvd_iff_le.2 ((hT P).1 hP).2)
    refine Ideal.prime_of_isPrime ?_ ((hT P).1 hP).1.isPrime
    rintro rfl
    exact hJ (le_bot_iff.1 ((hT _).1 hP).2)
  · intro r hr
    refine Submodule.mem_colon.2 fun z hz => mem_of_local M _ fun Q hQ => ?_
    by_cases hle : M.colon (dual h M : Set V) ≤ Q
    · obtain ⟨s, hs1, hs2⟩ := (exists_tors hσ hs hM hJ hQ hle).2.2
      refine ⟨s, hs1, ?_⟩
      rw [smul_comm]
      exact hs2 z hz r (Ideal.dvd_iff_le.1 (Finset.dvd_prod_of_mem _ ((hT Q).2 ⟨hQ, hle⟩)) hr)
    · obtain ⟨s, hs1, hs2⟩ := Set.not_subset.1 hle
      exact ⟨s, hs2, Submodule.mem_colon.1 hs1 _ (Submodule.smul_mem _ r hz)⟩
end GlobalTheory.MaxLatStruct
