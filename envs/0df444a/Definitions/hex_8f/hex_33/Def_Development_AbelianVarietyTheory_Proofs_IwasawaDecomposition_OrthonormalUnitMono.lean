-- Prove2me | Definitions.hex_8f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrthonormalUnitMono
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrthonormalUnitMono
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:30:27.144658+00:00
-- url     : https://prove2.me/theorems/8f338fc1-a8a0-5d40-8d81-abcb4ec3215b
-- title:
--   Orthonormal Unit Mono
-- statement:
--   Definitions and structural lemmas for Orthonormal Unit Mono, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OrthonormalUnitMono.lean

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.Mem.Osc Matrix
open scoped ComplexOrder
namespace GlobalTheory.FockParseval
open MvPolynomial GlobalTheory.FockSeq
variable {σ : Type} [DecidableEq σ]
def unitMono (F : Fock σ) (α : σ →₀ ℕ) : F.H := (wt α)⁻¹ • F.ι (monomial α 1)
end GlobalTheory.FockParseval


