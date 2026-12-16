-- Prove2me | Definitions.hex_c6.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlanarOfDenseCarriersStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlanarOfDenseCarriersStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:44:39.189461+00:00
-- url     : https://prove2.me/theorems/c6c90703-bb65-5e5f-8ee0-1691373d5903
-- title:
--   Planar Of Dense Carriers Statement
-- statement:
--   Definitions and structural lemmas for Planar Of Dense Carriers Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PlanarOfDenseCarriersStatement.lean

import Mathlib
import Definitions.hex_31.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlanarOfDenseCarriers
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


