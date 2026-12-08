-- Prove2me | Definitions.hex_0e.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KoecherPrincipleFlagDomainFrequenciesNonneg
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KoecherPrincipleFlagDomainFrequenciesNonneg
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T06:45:53.543298+00:00
-- url     : https://prove2.me/theorems/0eed8977-61fc-5a2b-9f3e-84e3e90f8ea3
-- title:
--   Koecher Principle Flag Domain Frequencies Nonneg
-- statement:
--   Definitions and structural lemmas for Koecher Principle Flag Domain Frequencies Nonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/KoecherPrincipleFlagDomainFrequenciesNonneg.lean

import Mathlib
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrbitThickSt
import Definitions.hex_f0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FjCauchyBound
import Definitions.hex_47.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivityHolds
import Definitions.hex_ad.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_M3bNormHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CuspFrom Filter Topology
namespace GlobalTheory.Koecher
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
end GlobalTheory.Koecher
namespace GlobalTheory
end GlobalTheory


