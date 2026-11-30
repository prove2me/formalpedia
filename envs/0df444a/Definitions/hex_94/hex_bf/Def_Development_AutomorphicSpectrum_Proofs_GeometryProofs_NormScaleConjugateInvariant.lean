-- Prove2me | Definitions.hex_94.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormScaleConjugateInvariant
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormScaleConjugateInvariant
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T10:12:01.422356+00:00
-- url     : https://prove2.me/theorems/94bfacde-232f-55b2-9605-f470abcc1982
-- title:
--   Norm Scale Conjugate Invariant
-- statement:
--   Definitions and structural lemmas for Norm Scale Conjugate Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NormScaleConjugateInvariant.lean

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_cd.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsComplexPointNonvanishingStatement
import Definitions.hex_a7.hex_35.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
end GlobalTheory.CompanionTheory.Ar.Flat


