-- Prove2me | solution 1 for PI.IntegralDiscriminantMembership.mem_O_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:39:16.322408+00:00
-- url     : https://prove2.me/submissions/b4abddd4-d892-439d-a4d4-72062295bb79

import Mathlib
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
import Definitions.hex_0e.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityUnderRingMap_MemIntegerOfIsIntegralMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_20.hex_6c.Thm_Formalism_MainNotions_StandardLattice_cj_cj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open PI PI.IntegralDiscriminantMembership
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
namespace PI.IntegralDiscriminantMembership
theorem _root_.solution {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E) (x : E) :
    x ∈ M.L.O ↔ (∃ a : 𝒪[F], algebraMap F E a = x + M.L.cj x) ∧
      ∃ b : 𝒪[F], algebraMap F E b = x * M.L.cj x := by
  constructor
  · intro hx
    have hcx : M.L.cj x ∈ M.L.O := by
      rw [M.L.O_def] at hx ⊢
      exact hx.map ((M.L.cj : E →ₐ[F] E).restrictScalars 𝒪[F])
    have ht : x + M.L.cj x ∈ M.L.O := M.L.O.add_mem hx hcx
    have hn : x * M.L.cj x ∈ M.L.O := M.L.O.mul_mem hx hcx
    obtain ⟨t, htd⟩ := (M.L.cj_fix (x + M.L.cj x)).mp (by rw [map_add, M.L.cj_cj, add_comm])
    obtain ⟨n, hnd⟩ := (M.L.cj_fix (x * M.L.cj x)).mp (by rw [map_mul, M.L.cj_cj, mul_comm])
    refine ⟨⟨⟨t, mem_integer_of_isIntegral_map M ((M.L.O_def _).mp (htd ▸ ht))⟩, htd⟩,
      ⟨⟨n, mem_integer_of_isIntegral_map M ((M.L.O_def _).mp (hnd ▸ hn))⟩, hnd⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    rw [M.L.O_def]
    have hdeg : (Polynomial.C b - Polynomial.C a * Polynomial.X : Polynomial 𝒪[F]).degree < 2 :=
      lt_of_le_of_lt (by compute_degree) (by norm_num)
    refine ⟨Polynomial.X ^ 2 + (Polynomial.C b - Polynomial.C a * Polynomial.X),
      Polynomial.monic_X_pow_add hdeg, ?_⟩
    have h1 : algebraMap 𝒪[F] E a = x + M.L.cj x := by
      rw [IsScalarTower.algebraMap_apply 𝒪[F] F E]
      exact ha
    have h2 : algebraMap 𝒪[F] E b = x * M.L.cj x := by
      rw [IsScalarTower.algebraMap_apply 𝒪[F] F E]
      exact hb
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_sub, Polynomial.eval₂_C,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, h1, h2]
    ring
end PI.IntegralDiscriminantMembership
