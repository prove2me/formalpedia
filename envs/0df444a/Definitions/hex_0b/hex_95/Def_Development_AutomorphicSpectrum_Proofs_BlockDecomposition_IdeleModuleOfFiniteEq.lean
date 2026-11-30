-- Prove2me | Definitions.hex_0b.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdeleModuleOfFiniteEq
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdeleModuleOfFiniteEq
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:35:32.931792+00:00
-- url     : https://prove2.me/theorems/0b955734-452a-50bf-92ce-eff17305780d
-- title:
--   Idele Module Of Finite Eq
-- statement:
--   Definitions and structural lemmas for Idele Module Of Finite Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdeleModuleOfFiniteEq.lean

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open scoped NumberField.AdeleRing nonZeroDivisors
set_option synthInstance.maxSize 1000
namespace GlobalTheory.CompanionTheory.EisTF
open PositivityTheory.RgEis PositivityTheory.RgEis.TF GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup
variable {k : Type} [Field k] [NumberField k]
def integrand (g : (Unit → FiniteAdeleRing (𝓞 k) k) → ℂ) (ω : HeckeCharacter k) (n : ℕ)
    (b : (FiniteAdeleRing (𝓞 k) k)ˣ) : ℂ :=
  g (fun _ ↦ (b : FiniteAdeleRing (𝓞 k) k)) * (ω.toIdele (ofFinite b) : ℂ) *
    ((ideleModule k (ofFinite b) : ℝ) : ℂ) ^ (((n : ℝ) : ℝ) : ℂ)
end GlobalTheory.CompanionTheory.EisTF


