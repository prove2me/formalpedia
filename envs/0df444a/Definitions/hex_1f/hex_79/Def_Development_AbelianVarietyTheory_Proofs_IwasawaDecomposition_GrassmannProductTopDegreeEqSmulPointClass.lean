-- Prove2me | Definitions.hex_1f.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannProductTopDegreeEqSmulPointClass
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannProductTopDegreeEqSmulPointClass
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:57:27.411485+00:00
-- url     : https://prove2.me/theorems/1f79ce35-cdae-5d26-9ea1-0161c27eafa1
-- title:
--   Grassmann Product Top Degree Eq Smul Point Class
-- statement:
--   Definitions and structural lemmas for Grassmann Product Top Degree Eq Smul Point Class, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GrassmannProductTopDegreeEqSmulPointClass.lean

import Mathlib
import Definitions.hex_e7.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootToFlag
import Definitions.hex_d6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleFormEqMulPointClassValueStatement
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
namespace GlobalTheory.GrassTopDim
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [local instance] MvPolynomial.weightedGradedAlgebra
end GlobalTheory.GrassTopDim


