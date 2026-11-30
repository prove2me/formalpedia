-- Prove2me | Definitions.hex_7c.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPlaceOfNotMemGenFibre
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPlaceOfNotMemGenFibre
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:56:35.902699+00:00
-- url     : https://prove2.me/theorems/7c150b25-f642-5285-aede-23af46d03eb8
-- title:
--   Exists Place Of Not Mem Gen Fibre
-- statement:
--   Definitions and structural lemmas for Exists Place Of Not Mem Gen Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsPlaceOfNotMemGenFibre.lean

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_aa.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFlagDegreeStatement
import Definitions.hex_3f.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BirationalLatticeHeightFormulaStatement
import Definitions.hex_29.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointNormalCoords
import Definitions.hex_a4.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionsTwoComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
namespace GlobalTheory.CompanionTheory.Ar.Flat
section Local
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {F : Type} [Field F] [NumberField F]
end Local
end GlobalTheory.CompanionTheory.Ar.Flat


