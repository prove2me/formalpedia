-- Prove2me | Definitions.hex_e2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmRep
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmRep
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:15:29.118794+00:00
-- url     : https://prove2.me/theorems/e2dee4ab-1444-5d70-88da-2dc379a1af03
-- title:
--   Sm Rep
-- statement:
--   Definitions and structural lemmas for Sm Rep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SmRep.lean

import Mathlib
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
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
namespace GlobalTheory.SmGL
structure SmRep (G : Type) [Group G] [TopologicalSpace G] : Type 1 where

  V : Type
  [acg : AddCommGroup V]
  [mod : Module ℂ V]

  ρ : Representation ℂ G V
  smooth : IsSmooth ρ
attribute [instance] SmRep.acg SmRep.mod
def SmRep.ofIrr {G : Type} [Group G] [TopologicalSpace G] (σ : IrrRep G) : SmRep G :=
  ⟨σ.V, σ.ρ, σ.smooth⟩
section Inhabitant
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
example : Nontrivial (SmRep.ofIrr (IrrRep.ofChar (1 : GL (Fin 1) k →* ℂˣ) isSmoothChar_one)).V :=
  inferInstanceAs (Nontrivial ℂ)
end Inhabitant
end GlobalTheory.SmGL


