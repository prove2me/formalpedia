-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NullFr.FieldDec.exists_dec_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:04:40.904743+00:00
-- url     : https://prove2.me/submissions/64486741-6dc4-4099-8bc7-cb611a483ca9

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_42.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFieldIdemOne
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_03.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompInfSingleInfSelf
import Theorems.hex_a0.hex_26.Thm_GlobalTheory_CompanionTheory_NullFr_FieldDec_exists_dec_section
import Theorems.hex_f1.hex_5c.Thm_GlobalTheory_CompanionTheory_NullFr_FieldDec_singleTens_continuous
import Theorems.hex_f4.hex_ad.Thm_GlobalTheory_CompanionTheory_NullFr_FieldDec_neBot_fin
import Theorems.hex_29.hex_82.Thm_GlobalTheory_CompanionTheory_NullFr_FieldDec_finite_of_numberField
import Theorems.hex_15.hex_bf.Thm_GlobalTheory_CompanionTheory_NullFr_FieldDec_artinian_tens
import Theorems.hex_79.hex_29.Thm_GlobalTheory_CompanionTheory_NullFr_FieldDec_reduced_tens
import Theorems.hex_29.hex_28.Thm_GlobalTheory_AdelicU_Supp_compFin_singleTens_self
import Theorems.hex_91.hex_70.Thm_GlobalTheory_AdelicU_Supp_singleTens_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AdelicU.Supp.compFin_singleTens_self



set_option autoImplicit false
open MeasureTheory Topology Filter GlobalTheory.CompanionTheory.NullFr
open scoped NNReal ENNReal Matrix
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NullFr GlobalTheory.CompanionTheory.NullFr.FieldDec
open scoped TensorProduct
open NumberField IsDedekindDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
variable [NumberField E]
namespace GlobalTheory.CompanionTheory.NullFr.FieldDec
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → AF F ⊗[F] E),
      IsFieldDec (GlobalTheory.AdelicU.Supp.singleTens E v 1) f ∧ ∀ j, NonDiscreteAt (f j) := by
  have := neBot_fin (F := F) v
  have := finite_of_numberField (F := F) (E := E)
  have := artinian_tens (F := F) (E := E) (Fv F v)
  have := reduced_tens (F := F) (E := E) (Fv F v)
  have : IsModuleTopology (Fv F v) (Fv F v ⊗[F] E) := ⟨rfl⟩
  have : ContinuousSMul (Fv F v) (Fv F v ⊗[F] E) := IsModuleTopology.toContinuousSMul _ _
  exact exists_dec_section (k := Fv F v) (GlobalTheory.AdelicU.Supp.singleTens E v) (compFin F E v) (singleTens_continuous v)
    (GlobalTheory.AdelicU.Supp.compFin_singleTens_self v) (GlobalTheory.AdelicU.Supp.singleTens_mul v)
end GlobalTheory.CompanionTheory.NullFr.FieldDec
