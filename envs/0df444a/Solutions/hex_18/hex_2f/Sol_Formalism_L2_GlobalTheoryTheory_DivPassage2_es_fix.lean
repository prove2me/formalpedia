-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.DivPassage2.es_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:01:31.269386+00:00
-- url     : https://prove2.me/submissions/bf5c1d36-11b0-4f45-9f58-c06e1f0a7629

import Definitions.hex_57.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_PassageAtBaseSymmetricLevels
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.DivPassage2
open Formalism.L2.Indef Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K] {D0 D1 : ℕ} (A : LevelAmb K D0 D1)
namespace Formalism.L2.GlobalTheoryTheory.DivPassage2
theorem _root_.solution (hO1 : ∀ s, A.es s * A.es s = A.es s) (P : Matrix (Fin A.Dg) (Fin A.Dg) K) (s : A.S)
    (hc : A.es s * P = P * A.es s) {x : Fin A.Dg → K} (hx : x ∈ LinearMap.range (P * A.es s).mulVecLin) :
    A.es s *ᵥ x = x := by
  obtain ⟨z, rfl⟩ := hx
  show A.es s *ᵥ ((P * A.es s) *ᵥ z) = (P * A.es s) *ᵥ z
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hc, Matrix.mul_assoc, hO1 s]
end Formalism.L2.GlobalTheoryTheory.DivPassage2
