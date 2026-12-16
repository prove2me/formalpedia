-- Prove2me | Definitions.hex_30.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellsOfChartsPolynomial
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellsOfChartsPolynomial
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:47:27.149211+00:00
-- url     : https://prove2.me/theorems/307156b1-4c73-562a-b845-8c03770f6ffe
-- title:
--   Cells Of Charts Polynomial
-- statement:
--   Definitions and structural lemmas for Cells Of Charts Polynomial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellsOfChartsPolynomial.lean

import Mathlib
import Definitions.hex_44.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompGvec
import Definitions.hex_32.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedIUnionCell
import Definitions.hex_bc.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsClosedSubschemeOpenPieces
import Definitions.hex_9d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteNormalFlatClosure
import Definitions.hex_a3.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNormalMvPolynomialOfIsNormal
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueLiftSpecOfIsLocalizationAway
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.LocM GlobalTheory.LieMet GlobalTheory.DRFlag GlobalTheory.GrCl
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.FlagMod (ev tanPull initSpan)
open GlobalTheory.FlagEmb (plN plk lform LeftInv)
open GlobalTheory.ProjSpace (pt)
namespace GlobalTheory.GrCl
end GlobalTheory.GrCl


