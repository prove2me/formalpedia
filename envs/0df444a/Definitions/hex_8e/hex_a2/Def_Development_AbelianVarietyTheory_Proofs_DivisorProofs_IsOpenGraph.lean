-- Prove2me | Definitions.hex_8e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenGraph
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenGraph
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:23:03.111365+00:00
-- url     : https://prove2.me/theorems/8ea242cd-221a-4de3-9b33-bcd5efa3d4b8
-- title:
--   Is Open Graph
-- statement:
--   Definitions and structural lemmas for Is Open Graph, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenGraph.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.PrimLift
variable {X : Type} [TopologicalSpace X]
def Etale (_P : Set X → (X → ℂ) → Prop) : Type := X × ℂ
instance (P : Set X → (X → ℂ) → Prop) : TopologicalSpace (Etale P) :=
  TopologicalSpace.generateFrom
    {S | ∃ O f, P O f ∧ S = (fun y => ((y, f y) : X × ℂ)) '' O}
def Etale.proj (P : Set X → (X → ℂ) → Prop) : Etale P → X := Prod.fst
def Etale.mk (P : Set X → (X → ℂ) → Prop) (y : X) (c : ℂ) : Etale P := ((y, c) : X × ℂ)
def Etale.val {P : Set X → (X → ℂ) → Prop} (e : Etale P) : ℂ := (e : X × ℂ).2
end GlobalTheory.PrimLift


