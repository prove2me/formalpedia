-- Prove2me | Definitions.hex_f3.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CovMap
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CovMap
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:20:43.575313+00:00
-- url     : https://prove2.me/theorems/f317f6ca-9788-5ab8-be31-f1342d8d7f3c
-- title:
--   Cov Map
-- statement:
--   Definitions and structural lemmas for Cov Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CovMap.lean

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C
namespace GlobalTheory.CompanionTheory.CoVC
abbrev E : Type := Fin 2 → ℂ
def mk (a b : E) : M22 := fun i => ![a i, b i]
def hOf (κ : M22) (v t : ℂ) : M22 := Matrix.of.symm (Matrix.of κ * !![0, v; 1, t])
def xOf (v t : ℂ) : E := ![-t / v, 1 / v]
def covMap (w : M22 × ℂ × E) : ℂ × (M22 × E) :=
  (w.2.2 0 - w.2.1, hOf w.1 w.2.1 (w.2.2 1), xOf w.2.1 (w.2.2 1))
end GlobalTheory.CompanionTheory.CoVC


