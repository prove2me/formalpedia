-- Prove2me | Definitions.hex_5c.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSerreGen
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSerreGen
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:44:24.279052+00:00
-- url     : https://prove2.me/theorems/5cb9bfce-2a9f-56d4-bc3f-55ea6a5c4a91
-- title:
--   PSerre Gen
-- statement:
--   Definitions and structural lemmas for PSerre Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSerreGen.lean

import Mathlib
import Definitions.hex_f9.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AmpleSt
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
namespace SerreGen
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)] {V : Ideal (MRingOver S ι)}
def chartExp (c : ∀ k, ι k) (d : K → ℕ) : (Σ k, ι k) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun q => if q.2 = c q.1 then d q.1 else 0
end SerreGen
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


