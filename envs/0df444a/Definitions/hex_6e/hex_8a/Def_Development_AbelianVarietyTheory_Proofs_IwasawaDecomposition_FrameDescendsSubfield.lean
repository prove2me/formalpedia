-- Prove2me | Definitions.hex_6e.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameDescendsSubfield
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameDescendsSubfield
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T01:11:26.911178+00:00
-- url     : https://prove2.me/theorems/6e8a305d-a62e-516f-b45d-0769efed6728
-- title:
--   Frame Descends Subfield
-- statement:
--   Definitions and structural lemmas for Frame Descends Subfield, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FrameDescendsSubfield.lean

import Mathlib
import Definitions.hex_9a.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsNatDiagIffIsDiag
import Definitions.hex_af.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineOpenChartCompStructureEqSpMap
import Definitions.hex_3e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameBaseChangeRingHom
import Definitions.hex_5a.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EchelonLowerTriangularOfIsUnitStatement
import Theorems.hex_61.hex_dc.Thm_GlobalTheory_FlagMod_initSpan_le_of_tri

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.DRFlag
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.FlagMod (tanPull initSpan initSpan_le_of_tri)
namespace GlobalTheory.FrameDescent
section Lin
variable {K N : Type} [Field K] [AddCommGroup N] [Module K N] {m : ℕ}
end Lin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
end GlobalTheory.FrameDescent


