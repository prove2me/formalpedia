-- Prove2me | Definitions.hex_87.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLogNormSecIntegrable
-- name    : GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLogNormSecIntegrable
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:50:16.436781+00:00
-- url     : https://prove2.me/theorems/8793ca04-5e99-51a9-8c27-ad11f6126d98
-- title:
--   St Log Norm Sec Integrable
-- statement:
--   Definitions and structural lemmas for St Log Norm Sec Integrable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/StLogNormSecIntegrable.lean

import Mathlib
import Definitions.hex_68.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETrunc
import Theorems.hex_77.hex_fe.Thm_ReciprocityTheory_AnForm_M_projLine_isHolomorphicSection
import Theorems.hex_67.hex_ae.Thm_ReciprocityTheory_AnForm_M_projLine_isSmoothPotential

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection MIntegrable logNormSec)
def LogNormSecIntegrable.Statement : Prop :=
  ∀ {D : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas D X) (L : LocPot X)
    (s : X → X → ℂ), IsPotential A L → IsSection A L s → Dense (secOpen s) →
    ∀ Φ : Fin D → LocPot X, (∀ i, IsPotential A (Φ i)) → MIntegrable A Φ (logNormSec L s)
section Inhabitants
open ReciprocityTheory.AnForm.M (p1 fsPot projectiveLinePairSection projLine_isSmoothPotential projLine_isHolomorphicSection)
end Inhabitants
end GroundTheory.Heights₂.Heights.AnalyticLimit


