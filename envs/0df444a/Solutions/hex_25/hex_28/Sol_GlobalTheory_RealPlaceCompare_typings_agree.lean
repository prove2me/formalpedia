-- Prove2me | solution 1 for GlobalTheory.RealPlaceCompare.typings_agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:49:44.685437+00:00
-- url     : https://prove2.me/submissions/a4d9eecd-f877-44d1-9232-6f91bbf90193

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ActionCoordinates
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_aa.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqIsMulRightInvariant
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LintegralComplexEqLintegralSqrtMulExpStatement
import Definitions.hex_62.hex_87.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFibreFamilyEqAtContinuityPointStatement
import Definitions.hex_1b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadricStatement
import Definitions.hex_3c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FourierInversionHaarSymmFormStatement
import Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasurePreservingGlue
import Theorems.hex_e2.hex_62.Thm_GlobalTheory_RealPlaceCompare_sphere_iff
import Theorems.hex_3c.hex_e0.Thm_GlobalTheory_RealPlaceCompare_selfDual_iff
import Theorems.hex_7b.hex_a2.Thm_GlobalTheory_RealPlaceCompare_quotient_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RealPlaceCompare
open MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke
open scoped ENNReal
variable {P Q P' Q' : ℕ}
namespace GlobalTheory.RealPlaceCompare
theorem _root_.solution :
    (PerpendicularEmbedding.SelfDualReal ↔ ActionCoordinates.SelfDualMeasures) ∧
    (PerpendicularEmbedding.SphereMass ↔ ActionCoordinates.SphereVolume) ∧
    (PerpendicularEmbedding.CompactDualQuotient ↔ ActionCoordinates.QuotientMeasure) ∧
    (PerpendicularEmbedding.SelfDualReal ∧ PerpendicularEmbedding.SphereMass ∧ PerpendicularEmbedding.CompactDualQuotient ↔
      ActionCoordinates.RealPlaceMeasures) :=
  ⟨selfDual_iff, sphere_iff, quotient_iff,
    and_congr selfDual_iff (and_congr sphere_iff quotient_iff)⟩
end GlobalTheory.RealPlaceCompare
