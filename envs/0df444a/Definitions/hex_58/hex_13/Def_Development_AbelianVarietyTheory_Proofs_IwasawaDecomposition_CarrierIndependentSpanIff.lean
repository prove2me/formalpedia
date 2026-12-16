-- Prove2me | Definitions.hex_58.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarrierIndependentSpanIff
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarrierIndependentSpanIff
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:25:31.401085+00:00
-- url     : https://prove2.me/theorems/5813a486-f352-5e8e-8ec0-769b83a8a65e
-- title:
--   Carrier Independent Span Iff
-- statement:
--   Definitions and structural lemmas for Carrier Independent Span Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CarrierIndependentSpanIff.lean

import Mathlib
import Definitions.hex_44.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompGvec
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerNonzeroIffIndependentStatement
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_73.hex_6f.Thm_GlobalTheory_ProjSpace_span_range_eq_top_iff_ne_zero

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
open GlobalTheory.ProjSpace (pt_eq_pt_iff pt_str span_range_eq_top_iff_ne_zero)
end GlobalTheory.GrCl


