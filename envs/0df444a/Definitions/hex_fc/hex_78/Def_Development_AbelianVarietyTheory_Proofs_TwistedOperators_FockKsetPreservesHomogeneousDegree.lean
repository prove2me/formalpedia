-- Prove2me | Definitions.hex_fc.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockKsetPreservesHomogeneousDegree
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockKsetPreservesHomogeneousDegree
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T07:55:54.192963+00:00
-- url     : https://prove2.me/theorems/fc78f74c-53f5-4a76-8988-7c7884abd687
-- title:
--   Fock Kset Preserves Homogeneous Degree
-- statement:
--   Definitions and structural lemmas for Fock Kset Preserves Homogeneous Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockKsetPreservesHomogeneousDegree.lean

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FockDegree
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg
instance finiteDimensional_homog (σ : Type) [Finite σ] (d : ℕ) :
    FiniteDimensional ℂ (homog σ d) :=
  Module.Finite.iff_fg.2 (MvPolynomial.homogeneousSubmodule_fg σ ℂ d)
end GlobalTheory.FockDegree


