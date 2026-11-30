-- Prove2me | Definitions.hex_66.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatStab
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatStab
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:06:55.655319+00:00
-- url     : https://prove2.me/theorems/66173505-a76a-4586-8608-63387e625023
-- title:
--   Lat Stab
-- statement:
--   Definitions and structural lemmas for Lat Stab, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/LatStab.lean

import Mathlib
import Definitions.hex_69.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace MassDataLevelSSteps.LatTop
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets Matrix MeasureTheory NumberField IsDedekindDomain
  Topology PI.AdicCompletionValuation
section Open
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [FiniteDimensional F E] (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}
end Open
section Mat
variable {A : Type} [Ring A] [TopologicalSpace A] [IsTopologicalRing A] {n : ℕ}
def matStab (M : Set (Fin n → A)) : Set (Matrix (Fin n) (Fin n) A) := {m | ∀ x ∈ M, m *ᵥ x ∈ M}
end Mat
section Grp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [FiniteDimensional F E] (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}
variable (L : Submodule (𝓞 E) (Fin n → E)) (hL : Submodule.span E (L : Set (Fin n → E)) = ⊤)
  (hfg : L.FG)
include hL hfg
end Grp
section Flag
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
  [FiniteDimensional F E] (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}
end Flag
end MassDataLevelSSteps.LatTop


