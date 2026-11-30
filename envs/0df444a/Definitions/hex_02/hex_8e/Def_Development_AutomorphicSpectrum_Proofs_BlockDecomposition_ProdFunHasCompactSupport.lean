-- Prove2me | Definitions.hex_02.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdFunHasCompactSupport
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdFunHasCompactSupport
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T22:00:38.667819+00:00
-- url     : https://prove2.me/theorems/028ec86b-9e4c-55c9-9528-cc2fb1aa2c1a
-- title:
--   Prod Fun Has Compact Support
-- statement:
--   Definitions and structural lemmas for Prod Fun Has Compact Support, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProdFunHasCompactSupport.lean

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical ContDiff
set_option synthInstance.maxSize 1000
namespace GlobalTheory.CompanionTheory.EisTF
open PositivityTheory.RgEis PositivityTheory.RgEis.TF GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup
variable {k : Type} [Field k] [NumberField k]
def prodFun {κ : Type} (F : {w : InfinitePlace k // w.IsReal} → (κ → ℝ) → ℝ) (G : (κ → ℂ) → ℝ)
    (x : κ → mixedSpace k) : ℝ :=
  (∏ w, F w (fun j => (x j).1 w)) * ∏ w : {w : InfinitePlace k // w.IsComplex}, G (fun j => (x j).2 w)
variable {ι' : Type}
end GlobalTheory.CompanionTheory.EisTF


