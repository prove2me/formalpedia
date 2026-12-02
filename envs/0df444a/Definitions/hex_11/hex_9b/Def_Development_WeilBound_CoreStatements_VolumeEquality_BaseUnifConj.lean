-- Prove2me | Definitions.hex_11.hex_9b.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifConj
-- name    : Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifConj
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T17:29:39.433307+00:00
-- url     : https://prove2.me/theorems/119b4ba6-e161-540e-a5d2-a954b934c144
-- title:
--   Base Unif Conj
-- statement:
--   Definitions and structural lemmas for Base Unif Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BaseUnifConj.lean

import Definitions.hex_be.hex_09.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifConjA
import Definitions.hex_91.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConjugateUniversalFamilyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace SheetDecomposition
open AlgebraicGeometry CategoryTheory Limits NumberField MeasureTheory Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H} {Xo : Moduli D l}
  {c : Coeff l}
end SheetDecomposition


