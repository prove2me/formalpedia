-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisFin.chi_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:44:04.143454+00:00
-- url     : https://prove2.me/submissions/2595825a-53eb-4401-937f-8f9a65e2513c

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_34.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOfChiNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisFin
open PositivityTheory.RgEis PositivityTheory.RgEis.TF GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup
variable {k : Type} [Field k] [NumberField k]
namespace GlobalTheory.CompanionTheory.RgEisFin
theorem _root_.solution {ω : HeckeCharacter k} {M : ℕ} {a : FiniteAdeleRing (𝓞 k) k}
    (h : ¬ ∃ u ∈ finiteIntegralUnits k, InM M (a - (u : FiniteAdeleRing (𝓞 k) k))) :
    chi ω M a = 0 := by
  rw [chi, dif_neg h]
end GlobalTheory.CompanionTheory.RgEisFin
