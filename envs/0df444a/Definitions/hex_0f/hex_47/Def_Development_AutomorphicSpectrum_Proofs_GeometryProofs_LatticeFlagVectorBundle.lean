-- Prove2me | Definitions.hex_0f.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeFlagVectorBundle
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeFlagVectorBundle
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:32:52.897266+00:00
-- url     : https://prove2.me/theorems/0f4772a3-c1e0-49d2-80fd-cfc373bf7565
-- title:
--   Lattice Flag Vector Bundle
-- statement:
--   Definitions and structural lemmas for Lattice Flag Vector Bundle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeFlagVectorBundle.lean

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_57.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoherentLatticeClosureStatement
import Definitions.hex_f2.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameOpenNeighbourhoodStatement
import Definitions.hex_dc.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeSubQuotientSplitStatement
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
namespace GlobalTheory.CompanionTheory.Ar.FlagVB
section Flag
variable {Ω E : Type} [Field Ω] [AddCommGroup E] [Module Ω E] {r : ℕ}
end Flag
end GlobalTheory.CompanionTheory.Ar.FlagVB
namespace GlobalTheory.CompanionTheory.Ar
end GlobalTheory.CompanionTheory.Ar


