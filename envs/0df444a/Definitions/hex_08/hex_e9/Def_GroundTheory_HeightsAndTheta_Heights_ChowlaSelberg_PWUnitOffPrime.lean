-- Prove2me | Definitions.hex_08.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWUnitOffPrime
-- name    : GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWUnitOffPrime
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:59:30.095007+00:00
-- url     : https://prove2.me/theorems/08e91974-fbc4-5377-90bf-12632c2f3c26
-- title:
--   PWUnit Off Prime
-- statement:
--   Definitions and structural lemmas for PWUnit Off Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWUnitOffPrime.lean

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField NumberField.InfinitePlace Module GroundTheory.Global GroundTheory.Global.Elliptic FractionalIdeal
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K]
variable (σ : K →+* ℂ)
variable (hK : finrank ℚ K = 2) [IsTotallyComplex K]
include hK
variable [Algebra.IsQuadraticExtension ℚ K] (S : PrimeDiscriminant K)
end
end GroundTheory.Heights₂.Heights.ChowlaSelberg


