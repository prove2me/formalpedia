-- Prove2me | Definitions.hex_d9.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HermPartIsHermitian
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_HermPartIsHermitian
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:11:04.688238+00:00
-- url     : https://prove2.me/theorems/d9a75582-057e-5ae5-bc5e-2b31bafebb6a
-- title:
--   Herm Part Is Hermitian
-- statement:
--   Definitions and structural lemmas for Herm Part Is Hermitian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/HermPartIsHermitian.lean

import Mathlib
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_10.hex_c3.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_TotallyPositiveExponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CuspAlgComparison
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions NumberField GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TotallyPositiveExponents
open Matrix hiding vec
open scoped ComplexOrder
section Host
variable {R : Ranks} (H : Host R)
end Host
section Forms
variable {R : Ranks} {H : Host R} {n : ℕ}
def mulR (c : Pl R → ℂ) (u : XR R n) : XR R n := fun τ i => c τ * u τ i
end Forms
end GlobalTheory.CuspAlgComparison
end


