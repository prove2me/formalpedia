-- Prove2me | Definitions.hex_b8.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitsMulRelationRearrangeCommRing
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitsMulRelationRearrangeCommRing
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:05:38.9928+00:00
-- url     : https://prove2.me/theorems/b89d2b54-b074-5034-9711-a285b99d3b7d
-- title:
--   Units Mul Relation Rearrange Comm Ring
-- statement:
--   Definitions and structural lemmas for Units Mul Relation Rearrange Comm Ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/UnitsMulRelationRearrangeCommRing.lean

import Mathlib
import Definitions.hex_65.hex_88.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JetLeftMem
import Definitions.hex_0c.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrobeniusGeneratorCorrespondenceStatement
import Definitions.hex_98.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermTorsionLiftCompatStatement
import Definitions.hex_09.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermFrobeniusTorsionSectionStatement
import Definitions.hex_20.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermJetUnitOnChartStatement
import Definitions.hex_df.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JetSectionGeneratorValueStatement
import Definitions.hex_65.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrobeniusTorsionGeneratorRelationStatement
import Definitions.hex_7e.hex_02.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermJetQuotientFormulaStatement
import Definitions.hex_7a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JetAugmentationOnePthPowerStatement
import Definitions.hex_02.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineBundleSectionDifferenceGeneratorStatement
import Definitions.hex_7f.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineBundleGeneratorCorrespondenceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Coc.Pf
end GlobalTheory.CompanionTheory.Ar.Coc.Pf


