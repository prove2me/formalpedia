-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NullFr.FieldDec.exists_dec_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:30:07.809146+00:00
-- url     : https://prove2.me/submissions/a2a14cbc-8e65-4a6a-abc0-762fda9848c2

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_42.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFieldIdemOne
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_03.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompInfSingleInfSelf
import Theorems.hex_a0.hex_26.Thm_GlobalTheory_CompanionTheory_NullFr_FieldDec_exists_dec_section
import Theorems.hex_b6.hex_87.Thm_GlobalTheory_CompanionTheory_NullFr_FieldDec_compInf_singleInf_self
import Theorems.hex_10.hex_c3.Thm_GlobalTheory_CompanionTheory_NullFr_FieldDec_singleInf_mul
import Theorems.hex_e3.hex_fe.Thm_GlobalTheory_CompanionTheory_NullFr_FieldDec_singleInf_continuous
import Theorems.hex_ba.hex_09.Thm_GlobalTheory_CompanionTheory_NullFr_FieldDec_neBot_inf
import Theorems.hex_29.hex_82.Thm_GlobalTheory_CompanionTheory_NullFr_FieldDec_finite_of_numberField
import Theorems.hex_15.hex_bf.Thm_GlobalTheory_CompanionTheory_NullFr_FieldDec_artinian_tens
import Theorems.hex_79.hex_29.Thm_GlobalTheory_CompanionTheory_NullFr_FieldDec_reduced_tens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
theorem _root_.solution (w : InfinitePlace F) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → AF F ⊗[F] E),
      IsFieldDec (singleInf E w 1) f ∧ ∀ j, NonDiscreteAt (f j) := by
  have := neBot_inf (F := F) w
  have := finite_of_numberField (F := F) (E := E)
  have := artinian_tens (F := F) (E := E) w.Completion
  have := reduced_tens (F := F) (E := E) w.Completion
  have : IsModuleTopology w.Completion (w.Completion ⊗[F] E) := ⟨rfl⟩
  have : ContinuousSMul w.Completion (w.Completion ⊗[F] E) := IsModuleTopology.toContinuousSMul _ _
  exact exists_dec_section (k := w.Completion) (singleInf E w) (compInf F E w) (singleInf_continuous w)
    (compInf_singleInf_self w) (singleInf_mul w)
end GlobalTheory.CompanionTheory.NullFr.FieldDec
