-- Prove2me | Definitions.hex_18.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_ComplexMetrics_Assembly
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexMetrics_Assembly
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T14:01:24.018147+00:00
-- url     : https://prove2.me/theorems/18c074ea-bc17-5c98-a32c-0331cfe0d112
-- title:
--   Assembly
-- statement:
--   Definitions and structural lemmas for Assembly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexMetrics/Assembly.lean

import Mathlib
import Definitions.hex_89.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ComplexPointsBase
import Definitions.hex_ec.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_ComplexMetrics_PProjPointContinuous
import Definitions.hex_10.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_ComplexMetrics_PFractionContinuous
import Definitions.hex_68.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_ComplexMetrics_PGermFraction
import Definitions.hex_e3.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_ComplexMetrics_PLocalLift
import Definitions.hex_de.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_ComplexMetrics_PRegularContinuous
import Theorems.hex_88.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_ComplexMetric_FractionContinuous_proof_b12fe639d2c8
import Theorems.hex_24.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_ComplexMetric_GermFraction_proof_3086be6fe279
import Theorems.hex_3e.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_ComplexMetric_LocalLift_proof_ed5c2b1ef5b2
import Theorems.hex_40.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_ComplexMetric_ProjPointContinuous_proof_37628a54b5d1
import Theorems.hex_86.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_ComplexMetric_RegularContinuous_proof_05977131be07

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory MonoidalCategory
universe u
noncomputable section
namespace ComplexMetric
theorem ProjPointContinuous.full : ProjPointContinuous.Statement.{u} :=
  ProjPointContinuous.proof
theorem FractionContinuous.full : FractionContinuous.Statement.{u} :=
  FractionContinuous.proof
theorem GermFraction.full : GermFraction.Statement.{u} :=
  GermFraction.proof
theorem LocalLift.full : LocalLift.Statement.{u} :=
  LocalLift.proof
theorem RegularContinuous.full : RegularContinuous.Statement.{u} :=
  RegularContinuous.proof ProjPointContinuous.full FractionContinuous.full GermFraction.full
    LocalLift.full
end ComplexMetric
namespace ProjScheme
variable {A : Type u} [CommRing A] {N : ℕ}
def standardMetricOf (X : ProjScheme A N) : X.ContinuousMetric (𝟙_ X.X.Modules) :=
  X.standardMetric ComplexMetric.RegularContinuous.full
def trivialBundleOf (X : ProjScheme A N) : X.HermitianLineBundle :=
  X.trivialBundle ComplexMetric.RegularContinuous.full
def standardMetricSelf (A : Type u) [CommRing A] (N : ℕ) :
    (ProjScheme.self A N).ContinuousMetric (𝟙_ (ProjScheme.self A N).X.Modules) :=
  (ProjScheme.self A N).standardMetricOf
def trivialBundleSelf (A : Type u) [CommRing A] (N : ℕ) : (ProjScheme.self A N).HermitianLineBundle :=
  (ProjScheme.self A N).trivialBundleOf
def standardMetricBase (A : Type u) [CommRing A] (N : ℕ) :
    (ProjScheme.base A N).ContinuousMetric (𝟙_ (ProjScheme.base A N).X.Modules) :=
  (ProjScheme.base A N).standardMetricOf
def trivialBundleBase (A : Type u) [CommRing A] (N : ℕ) : (ProjScheme.base A N).HermitianLineBundle :=
  (ProjScheme.base A N).trivialBundleOf
example (x : (ProjScheme.self ℤ 1).complexPoints (Int.castRingHom ℂ))
    (s : (ProjScheme.self ℤ 1).Fibre (𝟙_ (ProjScheme.self ℤ 1).X.Modules) x) :
    (standardMetricSelf ℤ 1).norm _ x s = ‖(ProjScheme.self ℤ 1).unitFibreEquiv x s‖ := rfl
end ProjScheme
end
end GroundTheory.Heights₂.Heights


