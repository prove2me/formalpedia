-- Prove2me | Definitions.hex_5b.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeStepAtlasRefinement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeStepAtlasRefinement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:21:35.957942+00:00
-- url     : https://prove2.me/theorems/5b052cfc-443d-5962-a889-7b56593e560e
-- title:
--   Lattice Step Atlas Refinement
-- statement:
--   Definitions and structural lemmas for Lattice Step Atlas Refinement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeStepAtlasRefinement.lean

import Mathlib
import Definitions.hex_44.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompGvec
import Definitions.hex_e9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeStepHoldsPullbackStatement
import Definitions.hex_76.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarrierMatrixTransferStatement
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
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.LocM GlobalTheory.LieMet GlobalTheory.DRFlag GlobalTheory.GrCl
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.FlagMod (ev tanPull initSpan)
open GlobalTheory.FlagEmb (plN plk lform LeftInv)
open GlobalTheory.ProjSpace (pt)
namespace GlobalTheory.GrCl
end GlobalTheory.GrCl


