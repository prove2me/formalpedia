-- Prove2me | Definitions.hex_57.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTorusCharacter
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTorusCharacter
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T15:29:39.582172+00:00
-- url     : https://prove2.me/theorems/5773277e-16ab-5c46-9414-eefe51a724fb
-- title:
--   Cell Functor Torus Character
-- statement:
--   Definitions and structural lemmas for Cell Functor Torus Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorTorusCharacter.lean

import Mathlib
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_4a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCentralScalarDistinctGeometricLemmaCells
import Theorems.hex_a5.hex_35.Thm_GlobalTheory_IndLineGL_torusPt_one
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndLineGL.CellTorus
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.IndLineGL.CellTorus
namespace GlobalTheory.IndLineGL.CellTorus
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {m : ℕ} {b : Bool → Fin 3 → ℕ}
theorem torusPt_mem (g : ∀ j, (Σ i, Fin (b i j)) ≃ Fin (blk3 m j)) (t₁ t₂ : kˣ) :
    torusPt k m t₁ t₂ ∈ relParab k g := by
  refine (Subgroup.mem_pi _).2 fun j _ => ?_
  by_cases hj : j = 1
  · subst hj; rw [torusPt_one]; exact one_mem _
  · have : Subsingleton (Fin (blk3 m j)) := by
      fin_cases j
      · exact show Subsingleton (Fin 1) from inferInstance
      · exact absurd rfl hj
      · exact show Subsingleton (Fin 1) from inferInstance
    exact mem_parab.2 fun p q hpq => by rw [Subsingleton.elim p q] at hpq; exact absurd hpq (lt_irrefl _)
end GlobalTheory.IndLineGL.CellTorus
namespace GlobalTheory.IndLineGL.CellTorus
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {m : ℕ} {b : Bool → Fin 3 → ℕ}
end GlobalTheory.IndLineGL.CellTorus
namespace GlobalTheory.IndLineGL.CellTorus
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.IndLineGL.CellTorus
namespace GlobalTheory.IndLineGL.CellTorus
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped TensorProduct
end GlobalTheory.IndLineGL.CellTorus


