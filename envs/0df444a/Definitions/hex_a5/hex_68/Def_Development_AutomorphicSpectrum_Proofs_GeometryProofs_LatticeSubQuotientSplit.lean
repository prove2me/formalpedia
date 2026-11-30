-- Prove2me | Definitions.hex_a5.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeSubQuotientSplit
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeSubQuotientSplit
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:04:33.901856+00:00
-- url     : https://prove2.me/theorems/a568f4e1-4b4d-428a-bcb0-3a0702b31584
-- title:
--   Lattice Sub Quotient Split
-- statement:
--   Definitions and structural lemmas for Lattice Sub Quotient Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeSubQuotientSplit.lean

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_f2.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameOpenNeighbourhoodStatement
import Definitions.hex_57.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoherentLatticeClosureStatement
import Definitions.hex_df.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtLocalOrderFractionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.SatSub
open Submodule Module
variable {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E]
def cat {s k : ℕ} (e : Fin s → E) (n : Fin k → E) : Fin (s + k) → E := Sum.elim e n ∘ finSumFinEquiv.symm
end GlobalTheory.CompanionTheory.Ar.SatSub
namespace GlobalTheory.CompanionTheory.Ar
open Submodule Module SatSub
end GlobalTheory.CompanionTheory.Ar


