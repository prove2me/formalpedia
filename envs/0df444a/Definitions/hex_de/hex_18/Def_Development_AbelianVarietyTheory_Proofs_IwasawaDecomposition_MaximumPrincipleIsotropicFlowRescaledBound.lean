-- Prove2me | Definitions.hex_de.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MaximumPrincipleIsotropicFlowRescaledBound
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MaximumPrincipleIsotropicFlowRescaledBound
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T06:59:29.468576+00:00
-- url     : https://prove2.me/theorems/de18c994-d831-5c06-bb61-ce604a20f8f5
-- title:
--   Maximum Principle Isotropic Flow Rescaled Bound
-- statement:
--   Definitions and structural lemmas for Maximum Principle Isotropic Flow Rescaled Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MaximumPrincipleIsotropicFlowRescaledBound.lean

import Mathlib
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrbitThickSt
import Definitions.hex_f0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FjCauchyBound
import Definitions.hex_ad.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_M3bNormHolds
import Definitions.hex_d8.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_M3bExpHolds
import Definitions.hex_5f.hex_cd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_EmbeddingHermitianPairs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CuspFrom
namespace GlobalTheory.CuspStep
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
end GlobalTheory.CuspStep


