-- Prove2me | Definitions.hex_28.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannProductIntegralEqZeroOfMemRelIdeal
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannProductIntegralEqZeroOfMemRelIdeal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:51:26.536432+00:00
-- url     : https://prove2.me/theorems/28232aa7-30e1-5ccf-8ffd-0ac9e0a49799
-- title:
--   Grassmann Product Integral Eq Zero Of Mem Rel Ideal
-- statement:
--   Definitions and structural lemmas for Grassmann Product Integral Eq Zero Of Mem Rel Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GrassmannProductIntegralEqZeroOfMemRelIdeal.lean

import Mathlib
import Definitions.hex_e7.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootToFlag
import Definitions.hex_01.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagMapChernRootsX
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.GoodMetric GlobalTheory.LieBase GlobalTheory.GrassTop
open Classical
namespace GlobalTheory.GrassTop.RelVanish
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
noncomputable def numLin (H : Host E) (Dw : Datum H) : MvPolynomial ((E →+* ℂ) × ℕ) ℝ →ₗ[ℝ] ℝ :=
  GlobalTheory.Schubert.flagLin (GlobalTheory.AllWt.Psi H) (Dw.p + Dw.q) ∘ₗ (GlobalTheory.Schubert.flagMap Dw).toLinearMap ∘ₗ
    LinearMap.mulRight ℝ (rootDiscr Dw.mult) ∘ₗ (chernRoots Dw.mult).toLinearMap
end GlobalTheory.GrassTop.RelVanish
namespace GlobalTheory.GrassTop
end GlobalTheory.GrassTop


