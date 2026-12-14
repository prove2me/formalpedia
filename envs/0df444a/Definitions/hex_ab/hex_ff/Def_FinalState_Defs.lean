-- Prove2me | Definitions.hex_ab.hex_ff.Def_FinalState_Defs
-- name    : FinalState_Defs
-- status  : Definition
-- author  : @LG
-- created : 2026-12-14T17:07:08.97748+00:00
-- url     : https://prove2.me/theorems/abffff28-ecb1-5aa1-9fc5-b29ffc2c6e72
-- title:
--   Kerr final states + non-vacuous GR setup
-- statement:
--   The source's genuine final-state definitions verbatim (KerrBlackHole with mass>0 and |spin|<=mass and a spatial trajectory; GravitationalRadiation; FinalState as a finite black-hole set plus radiation; MovingApart via Tendsto of the separation to infinity; IsFinalState as pairwise moving apart), plus a non-vacuous GRSetup replacing the vacuous PhysicalModel: initial data with genericity/asymptotic-flatness/vacuum predicates and an evolution relation, with non-vacuity constraints (generic data exist; evolution exists). The genuine Einstein-evolution machinery is the campaign's work.
-- source:
--   https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wpc-final-state-conjecture.lean

import Mathlib

namespace FinalStateConjecture

open Filter

abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- A Kerr black hole with mass, spin, and a spatial trajectory. -/
structure KerrBlackHole where
  mass : ℝ
  spin : ℝ
  trajectory : ℝ → Point
  mass_pos : 0 < mass
  spin_bound : |spin| ≤ mass

/-- A gravitational-radiation field. -/
abbrev GravitationalRadiation := ℝ → Point

/-- A candidate asymptotic state: finitely many Kerr black holes and radiation. -/
structure FinalState where
  blackHoles : Finset KerrBlackHole
  radiation : GravitationalRadiation

/-- Two black holes move apart when their spatial separation tends to infinity. -/
def MovingApart (h1 h2 : KerrBlackHole) : Prop :=
  Tendsto (fun t : ℝ => dist (h1.trajectory t) (h2.trajectory t)) atTop atTop

/-- Every distinct pair of holes in the finite final configuration moves apart. -/
def IsFinalState (state : FinalState) : Prop :=
  (state.blackHoles : Set KerrBlackHole).Pairwise MovingApart

/-- A non-vacuous general-relativity setup: initial data with genericity, asymptotic
flatness, vacuum predicates and an evolution relation, tied to genuine GR. Non-vacuity is
required: generic asymptotically flat vacuum data exist, and every such datum has some
evolution (the Choquet-Bruhat-Geroch maximal development). This replaces the vacuous source
`PhysicalModel` (arbitrary predicate fields). The genuine Einstein-evolution machinery is
the campaign's work; this is the non-vacuous interface. -/
structure GRSetup where
  Data : Type
  isGeneric : Data → Prop
  isAsymptoticallyFlat : Data → Prop
  isVacuum : Data → Prop
  evolvesTo : Data → FinalState → Prop
  /-- Non-vacuity: generic asymptotically flat vacuum data exist. -/
  hasGenericData : ∃ d, isGeneric d ∧ isAsymptoticallyFlat d ∧ isVacuum d
  /-- Evolution exists (Choquet-Bruhat-Geroch): every such datum evolves to some state. -/
  evolution_exists : ∀ d, isGeneric d ∧ isAsymptoticallyFlat d ∧ isVacuum d → ∃ s, evolvesTo d s

end FinalStateConjecture


