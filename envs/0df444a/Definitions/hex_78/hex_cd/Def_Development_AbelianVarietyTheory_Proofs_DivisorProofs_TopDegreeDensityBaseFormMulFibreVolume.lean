-- Prove2me | Definitions.hex_78.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeDensityBaseFormMulFibreVolume
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeDensityBaseFormMulFibreVolume
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:24:16.134381+00:00
-- url     : https://prove2.me/theorems/78cdfbc3-dd9b-504c-84d0-b8f51d1ed455
-- title:
--   Top Degree Density Base Form Mul Fibre Volume
-- statement:
--   Definitions and structural lemmas for Top Degree Density Base Form Mul Fibre Volume, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopDegreeDensityBaseFormMulFibreVolume.lean

import Mathlib
import Definitions.hex_58.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BsLApply
import Definitions.hex_11.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensMulPullHeadL
import Theorems.hex_0b.hex_96.Thm_GlobalTheory_LocFub_TopDens_dens_add
import Theorems.hex_c0.hex_f9.Thm_GlobalTheory_LocFub_TopDens_dens_smul
import Theorems.hex_1b.hex_9c.Thm_GlobalTheory_LocFub_TopDens_dens_zero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc GlobalTheory.FlagCell2
open GlobalTheory.FlagFibre (Low)
open scoped Matrix ContDiff ComplexOrder ENNReal Classical
set_option autoImplicit false
namespace GlobalTheory.FlagCell2.BaseVol
open GlobalTheory.LocFub.TopDens (dens_smul dens_add dens_zero)
variable {n d : ℕ} {J : Type}
end GlobalTheory.FlagCell2.BaseVol


