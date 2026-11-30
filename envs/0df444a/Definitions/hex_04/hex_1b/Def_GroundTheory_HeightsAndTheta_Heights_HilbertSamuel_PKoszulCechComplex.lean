-- Prove2me | Definitions.hex_04.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechComplex
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechComplex
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T11:55:55.131164+00:00
-- url     : https://prove2.me/theorems/041b3998-1168-5afd-8fdc-5639c949b40b
-- title:
--   PKoszul Cech Complex
-- statement:
--   Definitions and structural lemmas for PKoszul Cech Complex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechComplex.lean

import Mathlib
import Definitions.hex_f3.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCech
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
namespace KoszulCechComplex
set_option linter.unusedSectionVars false
open KoszulCech GenTwistGenerated
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
def kosExt {V : Ideal (MRingOver S ι)} {R q n : ℕ} (φ : KosC S ι V R q n) (T : Finset (Fin R)) :
    KH.CechC S ι (MRingOver S ι ⧸ V) n :=
  if h : T.card = q then φ ⟨T, h⟩ else 0
end KoszulCechComplex
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


