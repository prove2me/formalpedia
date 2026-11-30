-- Prove2me | Definitions.hex_f6.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_ComplexFibre
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexFibre
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T12:06:41.045263+00:00
-- url     : https://prove2.me/theorems/f6edf107-1083-5d8a-aef7-5f75232e16e2
-- title:
--   Complex Fibre
-- statement:
--   Definitions and structural lemmas for Complex Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexFibre.lean

import Mathlib
import Definitions.hex_50.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_EvalStalk
import Definitions.hex_77.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_FinrankFibreAtOfIsInvertibleSheaf
import Theorems.hex_81.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_isOver_projPoint_3e5b786a5baa

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
namespace ProjScheme
variable {A : Type u} [CommRing A] {N : ℕ} (X : ProjScheme A N) {ρ : A →+* ℂ}
def point (x : X.complexPoints ρ) : X.X := Classical.choose x.2
lemma ι_point (x : X.complexPoints ρ) : X.ι.base (X.point x) = projPoint ρ x.1 :=
  Classical.choose_spec x.2
lemma isOver_point (x : X.complexPoints ρ) : IsOver ρ x.1.rep (X.ι.base (X.point x)) :=
  (X.ι_point x) ▸ isOver_projPoint ρ x.1
def evalAtPoint (x : X.complexPoints ρ) : locRing X.X (X.point x) →+* ℂ :=
  X.evalStalk (X.isOver_point x)
abbrev Fibre (L : X.X.Modules) (x : X.complexPoints ρ) : Type u :=
  fibreAt L (X.point x) (X.evalAtPoint x)
def sectionValue {L : X.X.Modules} (x : X.complexPoints ρ) {U : X.X.Opens} (hx : X.point x ∈ U)
    (s : ((preMod X.X).obj L).obj (op U)) : X.Fibre L x :=
  value _ hx s
end ProjScheme
end
end GroundTheory.Heights₂.Heights


