-- Prove2me | Definitions.hex_91.hex_8b.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_MatrixConjugateSums_Summand
-- name    : Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_MatrixConjugateSums_Summand
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T16:44:36.036081+00:00
-- url     : https://prove2.me/theorems/918bdef9-ce40-5bc5-9767-4224a1b4c901
-- title:
--   Summand
-- statement:
--   Definitions and structural lemmas for Summand, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/MatrixConjugateSums/Summand.lean

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_be.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneParameterSubgroupExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh
open scoped InnerProductSpace
namespace PositivityTheory.Rg.Cz.J
section LinAlg
variable {I G : Type} [Fintype I] [DecidableEq I] (T : G → Matrix I I ℂ)
def Stab (S : Submodule ℂ (EuclideanSpace ℂ I)) : Prop :=
  ∀ g, ∀ v ∈ S, WithLp.toLp 2 (T g *ᵥ v.ofLp) ∈ S
variable {T}
variable (T) in

def Good (D : Submodule ℂ (I → ℂ)) (v₀ : I → ℂ) (S : Submodule ℂ (EuclideanSpace ℂ I)) : Prop :=
  Stab T S ∧ (∀ v ∈ S, v.ofLp ∈ D) ∧ ∃ w ∈ S, ⟪w, WithLp.toLp 2 v₀⟫_ℂ ≠ 0
def Jm (S : Submodule ℂ (EuclideanSpace ℂ I)) : Matrix I (Fin (Module.finrank ℂ S)) ℂ :=
  Matrix.of fun i k => ((stdOrthonormalBasis ℂ S k : S) : EuclideanSpace ℂ I).ofLp i
end LinAlg
section Main
end Main
end PositivityTheory.Rg.Cz.J


