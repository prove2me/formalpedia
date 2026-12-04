-- Prove2me | solution 1 for GlobalTheory.CharMinor.family_cast_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:17:30.690377+00:00
-- url     : https://prove2.me/submissions/28531e88-53a4-4267-b978-782ffce72b49

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_f8.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_BiextChangeSecondFactor
import Definitions.hex_c4.hex_68.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieLab
import Definitions.hex_63.hex_46.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StarRingExtOfStar
import Definitions.hex_e6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCmTypeEmbeddingsIntoValuationRing
import Definitions.hex_68.hex_db.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmTypeDirectionsEigenbasisValuedIntegers
import Definitions.hex_6c.hex_39.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IdempotentEmbeddingsCard
import Definitions.hex_7e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValuationIntegersPadicComplete
import Definitions.hex_6d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonemptyUniformisedFormalChartAlgebraicPoint
import Definitions.hex_70.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPlaceUOfFrobeniusOrbit
import Definitions.hex_4f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCharactersBoundedMinorEigenspace
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.CharMinor
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs GlobalTheory.CharDepth IsLocalRing
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
namespace GlobalTheory.CharMinor
theorem _root_.solution {A : Type} (P : ∀ s : ℕ, (Fin s → A) → Prop) {ι : Type} {r : ι → ℕ} (g : ∀ i, Fin (r i) → A)
    {i j : ι} (h : i = j) : P _ (g i) ↔ P _ (g j) := by
  subst h; rfl
end GlobalTheory.CharMinor
