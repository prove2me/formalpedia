-- Prove2me | Definitions.hex_49.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineSmoothFormsBijective
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineSmoothFormsBijective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T06:30:39.694834+00:00
-- url     : https://prove2.me/theorems/49d19018-fdfa-5e16-baaa-5b564132c2bd
-- title:
--   Affine Smooth Forms Bijective
-- statement:
--   Definitions and structural lemmas for Affine Smooth Forms Bijective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AffineSmoothFormsBijective.lean

import Mathlib
import Definitions.hex_28.hex_3e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_AffineHodgeIsomorphisms_IsFormT
import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_6d.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_TopRes
import Definitions.hex_a0.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_ZarAbs
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_54.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GrCechFin
import Definitions.hex_f5.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CovGlue
import Definitions.hex_aa.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupH0NormalCoboundary
import Definitions.hex_2d.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmMapEqMOm
import Definitions.hex_1f.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctorId
import Definitions.hex_02.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OntoFormLaws
import Definitions.hex_be.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepresentativeRestrict
import Theorems.hex_94.hex_41.Thm_GlobalTheory_CompanionTheory_GrCech_inU_mono
import Theorems.hex_fc.hex_e0.Thm_GlobalTheory_CompanionTheory_GrVB_inU_mono
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace GlobalTheory.CompanionTheory.OmGlue
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT
variable {K : Type} [CommRing K] {Z : Scheme.{0}}
theorem inU_mono (q : Z ⟶ Spec (CommRingCat.of K)) {V V' : Z.Opens} (k : V' ≤ V) : inU q V' ≤ inU q V :=
  fun T hT x hx => k (hT hx)
end GlobalTheory.CompanionTheory.OmGlue


