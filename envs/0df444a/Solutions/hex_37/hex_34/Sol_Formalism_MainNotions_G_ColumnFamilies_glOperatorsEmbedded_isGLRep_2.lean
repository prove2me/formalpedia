-- Prove2me | solution 2 for Formalism.MainNotions.G.ColumnFamilies.glOperatorsEmbedded_isGLRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:01:38.943561+00:00
-- url     : https://prove2.me/submissions/35e66b94-6c24-4a10-b87f-49316e1214d2

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
import Definitions.hex_85.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DominantOfIsHighestWeightVectorPolynomial
import Theorems.hex_3f.hex_cc.Thm_Formalism_MainNotions_G_ColumnFamilies_glOperatorsEmbedded_commutator_relation
import Theorems.hex_71.hex_7d.Thm_Formalism_MainNotions_G_ColumnFamilies_glOperatorsEmbedded_iSup_weightSpace_eq_top
import Theorems.hex_7a.hex_2b.Thm_Formalism_MainNotions_G_ColumnFamilies_glOperatorsEmbedded_locallyFinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints Formalism.MainNotions.LemmaBAlt
variable {F : Type} [Field F] {N m m' k : ℕ} (LL : Letters (Fin N)) (S T : Set (Fin N)) (e : Fin m → Fin k)
  (e' : Fin m' → Fin k)
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (he : Function.Injective e) : IsGLRep (glOpsE F LL S e) :=
  ⟨glOperatorsEmbedded_commutator_relation LL S e he, glOperatorsEmbedded_locallyFinite LL S e, glOperatorsEmbedded_iSup_weightSpace_eq_top LL S e⟩
end Formalism.MainNotions.G.ColumnFamilies
