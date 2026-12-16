-- Prove2me | Definitions.hex_e9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeStepHoldsPullbackStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeStepHoldsPullbackStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:11:16.680942+00:00
-- url     : https://prove2.me/theorems/e9ff1158-bf49-54e0-ba3a-ef501ef30d37
-- title:
--   Lattice Step Holds Pullback Statement
-- statement:
--   Definitions and structural lemmas for Lattice Step Holds Pullback Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeStepHoldsPullbackStatement.lean

import Mathlib
import Definitions.hex_df.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeStepHoldsPullback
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


