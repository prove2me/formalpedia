-- Prove2me | Definitions.hex_05.hex_b1.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenDefs
-- name    : Development_DiscreteGroups_GlobalIrreducibility_DzGenDefs
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T14:00:38.093137+00:00
-- url     : https://prove2.me/theorems/05b11395-3304-5245-b8db-c84fdca1e38a
-- title:
--   Dz Gen Defs
-- statement:
--   Definitions and structural lemmas for Dz Gen Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGenDefs.lean

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL
namespace DiscreteGroups.sglob.DzType
def eOne (m : ℕ) : (Σ _ : Fin m, Fin 1) ≃ Fin m := Equiv.sigmaUnique (Fin m) fun _ => Fin 1
def psOne (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (m : ℕ) :=
  parInd (eOne m) (ofChar (1 : Levi k (fun _ : Fin m => Fin 1) →* ℂˣ))
def GenA : Prop :=
  GlobalTheory.Published.BernsteinUnitaryProductIrreducible →
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (m : ℕ),
      (psOne k m).IsIrreducible ∧ IsSpherical (psOne k m) ∧ HasCentralChar (psOne k m) 1
def LatticeFiniteCohomologyGeneratorBound : Prop :=
  ∀ (K Γ : Type) [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (m : ℕ)
    (L U : Matrix (Fin m) (Fin m) K), (∀ i j, i < j → L i j = 0) → (∀ i, U i i = 1) → (∀ i j, j < i → U i j = 0) →
    (∀ i j, v ((L * U) i j) ≤ 1) → (∀ i, v ((L * U) i i) = 1) → (∀ i j, i < j → v ((L * U) i j) < 1) →
    ∀ i j, i < j → v (U i j) < 1
end DiscreteGroups.sglob.DzType


