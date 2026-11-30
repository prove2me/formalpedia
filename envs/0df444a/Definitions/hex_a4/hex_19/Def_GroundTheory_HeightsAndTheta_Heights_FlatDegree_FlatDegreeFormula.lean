-- Prove2me | Definitions.hex_a4.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_FlatDegree_FlatDegreeFormula
-- name    : GroundTheory_HeightsAndTheta_Heights_FlatDegree_FlatDegreeFormula
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T09:43:40.148358+00:00
-- url     : https://prove2.me/theorems/a4198ad8-5dd6-4a1e-83e2-ad465cc4d30e
-- title:
--   Flat Degree Formula
-- statement:
--   Definitions and structural lemmas for Flat Degree Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlatDegree/FlatDegreeFormula.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FlatTheorem
open NumberField
noncomputable def rootDisc (F : Type*) [Field F] [NumberField F] : ℝ :=
  |(discr F : ℝ)| ^ ((1 : ℝ) / (Module.finrank ℚ F : ℝ))
def RootDiscriminantMonotone.Statement : Prop :=
  ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E],
    rootDisc K ≤ rootDisc E
structure FlatDegreeFormula (K E : Type*) [Field K] [NumberField K] [Field E]
    [NumberField E] where

  p : ℕ

  q' : ℕ

  logOm : ℝ

  d : ℝ

  formula : d = ((p : ℝ) - q') / 2 * logOm +
    q' * (2 * Real.log (rootDisc K) - Real.log (rootDisc E))
noncomputable def FlatDegreeFormula.inhabitant : FlatDegreeFormula ℚ (CyclotomicField 4 ℚ) where
  p := 2
  q' := 1
  logOm := 1
  d := (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / 2 * 1 +
    ((1 : ℕ) : ℝ) * (2 * Real.log (rootDisc ℚ) - Real.log (rootDisc (CyclotomicField 4 ℚ)))
  formula := rfl
def FlatDegreeBound.Statement : Prop :=
  ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
    (D : FlatDegreeFormula K E),
    |-D.d + ((D.p : ℝ) - D.q') / 2 * D.logOm| ≤ D.q' * Real.log (rootDisc E)
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FlatTheorem


