-- Prove2me | solution 1 for GlobalTheory.LocalisationBoundAtPoint.boundAtPoint_all_localisations_of_objectConditions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:58:01.793251+00:00
-- url     : https://prove2.me/submissions/2bd2c169-79c9-4048-80cd-1bec4c57a820

import Mathlib
import Definitions.hex_4e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoFiniteTrivialRepUnramifiedColumnPlacesAStatement
import Definitions.hex_ad.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerLengthBoundAtPointStatement
import Definitions.hex_e5.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoAnnihilatorAllOfTateDualityEulerCharStatement
import Definitions.hex_de.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateFinitenessAllOfLocalTateDualityStatement
import Definitions.hex_7b.hex_75.Def_Formalism_AdmissibleDesigns_RestrictedSevenEightOfFull
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_3c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BoundAtPointAllLocalisationsOfObjectConditionsAl
import Theorems.hex_fd.hex_ae.Thm_GlobalTheory_T_blochKatoAnnihilator_all_of_tateDuality_eulerChar
import Theorems.hex_10.hex_a7.Thm_GlobalTheory_T_globalLatticeIndexTheorem_of_lengthBoundAtPlaces
import Theorems.hex_f2.hex_e5.Thm_GlobalTheory_T_tateFinitenessAll_of_localTateDuality
import Theorems.hex_5c.hex_53.Thm_GlobalTheory_T_unramifiedTrivialH1f_of_decl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.LocalisationBoundAtPoint
namespace GlobalTheory.LocalisationBoundAtPoint
theorem _root_.solution : GlobalTheory.Published.GlobalArtinReciprocity → GlobalTheory.Published.BlochKatoLocal → Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK → ∀ D : D7, Formalism.MainNotions.N.K.Rows.AllDesignConditions D → TruncatedSeriesCountingIdentities.IntegralityFromMetric D := by
  intro hGAR hBK hLTD hLEC D h51 i r ρ π dc lenRow e' cB hR hA hl0 hl1
  have a51 := h51 i hl0 hl1 r ρ π dc lenRow e' cB hR hA
  obtain ⟨G1, G2, G3, G4, G5, G5x, G6, BK, TB, ROW, LIFT, Cont, SS, Decomp, Eps, Comparison₂, Shape, Font, H2, CFT⟩ := hA
  have TB78 : EmbeddingTypes.admTB i r π dc cB := fun w hw _ C hC => TB w hw C hC
  exact GlobalTheory.T.globalLatticeIndexTheorem_of_lengthBoundAtPlaces hGAR hLTD hLEC D i r ρ π dc lenRow e' cB G1 G2 G3 G4 G5 G5x G6 BK
    (GlobalTheory.T.blochKatoAnnihilator_all_of_tateDuality_eulerChar hBK hLTD hLEC D i) Cont Decomp Font (GlobalTheory.T.tateFinitenessAll_of_localTateDuality hLTD D i) Comparison₂ a51
    (GlobalTheory.T.unramifiedTrivialH1f_of_decl D i dc) ROW LIFT TB78 hl0 hl1
end GlobalTheory.LocalisationBoundAtPoint
