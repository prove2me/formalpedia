-- Prove2me | Definitions.hex_b1.hex_72.Def_Development_WeilBound_CoreStatements_FlagImmersions_FlagDegreeLinearFunctionals
-- name    : Development_WeilBound_CoreStatements_FlagImmersions_FlagDegreeLinearFunctionals
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:27:44.540307+00:00
-- url     : https://prove2.me/theorems/b1724961-9431-4e1e-b85d-02e5fe55b926
-- title:
--   Flag Degree Linear Functionals
-- statement:
--   Definitions and structural lemmas for Flag Degree Linear Functionals, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/FlagDegreeLinearFunctionals.lean

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Theorems.hex_8d.hex_5a.Thm_Formalism_DegreeFormula_PPowSum_degFl_C_mul
import Theorems.hex_8b.hex_20.Thm_Formalism_DegreeFormula_PPowSum_degFl_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top
namespace RootFieldNumerics
noncomputable def pa_degFlL (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) : RP Ψ N →ₗ[ℝ] ℝ where
  toFun F := degFl F
  map_add' P Q := Formalism.DegreeFormula.PPowSum.degFl_add P Q
  map_smul' c P := by
    rw [smul_eq_C_mul]
    exact Formalism.DegreeFormula.PPowSum.degFl_C_mul c P
end RootFieldNumerics


