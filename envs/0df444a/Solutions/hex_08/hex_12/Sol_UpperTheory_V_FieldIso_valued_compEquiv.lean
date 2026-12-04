-- Prove2me | solution 1 for UpperTheory.V.FieldIso.valued_compEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:34:08.951483+00:00
-- url     : https://prove2.me/submissions/0ded4e91-8994-465d-bdd3-296e4b1b7826

import Mathlib
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_a1.hex_88.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTransport
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_61.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_InfinitesimalCharacterPullback_HasInfCharPullSub
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 Formalism.L2.Host Formalism.L2.Host.CT GlobalTheory.CuspRep
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.FieldIso
variable {E F : Type} [Field E] [NumberField E] [IsTotallyComplex E] [Field F] [NumberField F] [IsTotallyComplex F] {a : ℕ}
variable (j : E ≃+* F)
open scoped WithZeroTopology
omit [IsTotallyComplex E] [IsTotallyComplex F]
namespace UpperTheory.V.FieldIso
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) (x : w.adicCompletion E) :
    Valued.v (compEquiv j w x) = Valued.v x := by
  refine (HeightOneSpectrum.denseRange_algebraMap E w).induction_on
    (p := fun x => Valued.v (compEquiv j w x) = Valued.v x) x
    (isClosed_eq ((Valued.continuous_valuation_of_surjective ((plMap j w).valuedAdicCompletion_surjective F)).comp
      (continuous_compEquiv j w))
      (Valued.continuous_valuation_of_surjective (w.valuedAdicCompletion_surjective E))) fun k => ?_
  rw [compEquiv_algebraMap]
  exact (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' _ _).trans
    ((valuation_plMap j w k).trans (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _).symm)
end UpperTheory.V.FieldIso
