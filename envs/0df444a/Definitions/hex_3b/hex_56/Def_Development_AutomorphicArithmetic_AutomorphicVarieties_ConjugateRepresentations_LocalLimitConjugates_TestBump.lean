-- Prove2me | Definitions.hex_3b.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_TestBump
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_TestBump
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T00:51:08.15767+00:00
-- url     : https://prove2.me/theorems/3b5623b2-f9ad-5317-92ce-018a973e34ee
-- title:
--   Test Bump
-- statement:
--   Definitions and structural lemmas for Test Bump, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConjugateRepresentations/LocalLimitConjugates/TestBump.lean

import Definitions.hex_fe.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_CasimirResolventProjection
import Definitions.hex_0a.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNonnegTestFunctionNearOne
import Definitions.hex_3b.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KFiniteVectorsDense
import Definitions.hex_7b.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousGLAdelicProjectionsInclusions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.UnitaryBC UpperTheory.V.Af UpperTheory.V.AlgRepEndIrreducible
open UpperTheory.V.Lit UpperTheory.V.Lit.Geo UpperTheory.V.Lit.Bor UpperTheory.V.Lit.Dr
open scoped TensorProduct GlobalTheory.CuspRep.CuspidalL2GL
open UpperTheory.V.Cj UpperTheory.V.Cj.H
section
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
def Bp (W S : Set (GA E a)) : Prop :=
  ∃ f : GA E a → ℝ, (fun g => (f g : ℂ)) ∈ Sm E a ∧ (∀ᶠ k in 𝓝 1, ∀ g, f (g * finGL E a k) = f g) ∧
    (∀ g, 0 ≤ f g) ∧ (∀ g ∈ S, 0 < f g) ∧ ∀ g ∉ W, f g = 0
end


