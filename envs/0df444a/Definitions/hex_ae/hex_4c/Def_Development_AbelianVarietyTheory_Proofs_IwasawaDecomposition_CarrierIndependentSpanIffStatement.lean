-- Prove2me | Definitions.hex_ae.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarrierIndependentSpanIffStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarrierIndependentSpanIffStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:47:52.898487+00:00
-- url     : https://prove2.me/theorems/ae4c3f0d-ca60-5b19-8c6b-f281c142947d
-- title:
--   Carrier Independent Span Iff Statement
-- statement:
--   Definitions and structural lemmas for Carrier Independent Span Iff Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CarrierIndependentSpanIffStatement.lean

import Mathlib
import Definitions.hex_58.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarrierIndependentSpanIff
import Definitions.hex_44.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompGvec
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


