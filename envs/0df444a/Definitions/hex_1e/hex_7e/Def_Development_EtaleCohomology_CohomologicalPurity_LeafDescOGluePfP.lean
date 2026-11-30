-- Prove2me | Definitions.hex_1e.hex_7e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDescOGluePfP
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafDescOGluePfP
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:41:47.220181+00:00
-- url     : https://prove2.me/theorems/1e7ed794-aee2-40ec-a0c4-4c6c77d3fd94
-- title:
--   Leaf Desc OGlue Pf P
-- statement:
--   Definitions and structural lemmas for Leaf Desc OGlue Pf P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDescOGluePfP.lean

import Definitions.hex_6c.hex_33.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDescPfGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
namespace LateralTheory.CohomologicalPurity.Cl
def LeafResK : Prop := ∀ (q : ℕ) (i : ℤ),
  (∀ s, Injective ((res _ (tw q i)).X s)) ∧ ∀ s < 0, IsZero ((res _ (tw q i)).X s)
def LeafZcPull : Prop := ∀ {R : Type} [CommRing R] (K : Cx R) {X' X : Scheme.{0}} (f : X' ⟶ X) (U' : X'.Opens)
  (U : X.Opens), U' ≤ f ⁻¹ᵁ U → ∀ (n : ℤ) (a : Sec (K.X n) X), a ∈ Zc K U n → Sec.res f a ∈ Zc K U' n
def LeafZcIn : Prop := ∀ {R : Type} [CommRing R] (K : Cx R) {X : Scheme.{0}} (U W V : X.Opens) (h : V ≤ W), V ≤ U →
  ∀ (n : ℤ) (a : Sec (K.X n) W.toScheme), a ∈ Zc K (W.ι ⁻¹ᵁ U) n → rs h a = 0
end LateralTheory.CohomologicalPurity.Cl


