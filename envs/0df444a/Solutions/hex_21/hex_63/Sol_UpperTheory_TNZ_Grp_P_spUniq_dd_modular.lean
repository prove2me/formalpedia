-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.P_spUniq.dd_modular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T13:24:39.69405+00:00
-- url     : https://prove2.me/submissions/72610673-a4c7-43b7-af7e-ed288ea04fbc

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_8a.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpUniq
import Theorems.hex_ae.hex_80.Thm_UpperTheory_TNZ_Grp_P_spUniq_sup_inf_etaSp
import Theorems.hex_52.hex_9c.Thm_UpperTheory_TNZ_Grp_P_spUniq_img_stable
import Theorems.hex_a5.hex_70.Thm_UpperTheory_TNZ_Grp_P_spUniq_img_inf
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_2b.hex_9b.Thm_GlobalTheory_SmGL_isSmooth_jacU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp.P_spUniq
variable {n : ℕ} (G : Grp k n)
variable {V : Type} [AddCommGroup V] [Module ℂ V] (I : Representation ℂ (GL (Fin n) k) V)
namespace UpperTheory.TNZ.Grp.P_spUniq
theorem _root_.solution (hI : IsSmooth I) [FiniteDimensional ℂ ↥(G.etaSp (jacU G.e I))] (X Y : Subrepresentation I) :
    dd G I (X ⊔ Y) + dd G I (X ⊓ Y) = dd G I X + dd G I Y := by
  have hJ := isSmooth_jacU G.e hI
  unfold dd
  rw [img_inf G I hI, show img G I (X ⊔ Y) = img G I X ⊔ img G I Y from Submodule.map_sup _ _ _,
    sup_inf_etaSp G _ hJ _ _ (img_stable G I X) (img_stable G I Y), inf_inf_distrib_right]
  have : FiniteDimensional ℂ ↥(img G I X ⊓ G.etaSp (jacU G.e I)) := Submodule.finiteDimensional_of_le inf_le_right
  have : FiniteDimensional ℂ ↥(img G I Y ⊓ G.etaSp (jacU G.e I)) := Submodule.finiteDimensional_of_le inf_le_right
  exact Submodule.finrank_sup_add_finrank_inf_eq _ _
end UpperTheory.TNZ.Grp.P_spUniq
