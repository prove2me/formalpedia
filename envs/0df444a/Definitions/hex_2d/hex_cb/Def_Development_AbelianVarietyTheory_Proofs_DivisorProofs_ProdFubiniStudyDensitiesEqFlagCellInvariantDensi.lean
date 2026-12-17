-- Prove2me | Definitions.hex_2d.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdFubiniStudyDensitiesEqFlagCellInvariantDensi
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdFubiniStudyDensitiesEqFlagCellInvariantDensi
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:09:10.808546+00:00
-- url     : https://prove2.me/theorems/2dcb9dd4-9cdd-5803-9796-1137dbce4f4c
-- title:
--   Prod Fubini Study Densities Eq Flag Cell Invariant Densi
-- statement:
--   Definitions and structural lemmas for Prod Fubini Study Densities Eq Flag Cell Invariant Densi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdFubiniStudyDensitiesEqFlagCellInvariantDensi.lean

import Definitions.hex_58.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BsLApply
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
namespace GlobalTheory.FlagCellDens
end GlobalTheory.FlagCellDens
namespace GlobalTheory.FlagCellDens
def lowEquiv {s k : ℕ} (hk : k ≤ s) : Fin k ≃ {a : Fin s // (a : ℕ) < k} where
  toFun j := ⟨Fin.castLE hk j, j.2⟩
  invFun a := ⟨a.1.1, a.2⟩
  left_inv j := rfl
  right_inv a := rfl
end GlobalTheory.FlagCellDens


