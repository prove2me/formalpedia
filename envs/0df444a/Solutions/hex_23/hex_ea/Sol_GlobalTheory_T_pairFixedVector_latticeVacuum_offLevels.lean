-- Prove2me | solution 1 for GlobalTheory.T.pairFixedVector_latticeVacuum_offLevels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:00:15.19649+00:00
-- url     : https://prove2.me/submissions/6d9797e9-3687-4d10-bf14-d9e57c4d497c

import Mathlib
import Definitions.hex_2a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PairFixedVectorLatticeVacuumOffLevels
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_6d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilMatrixCoefficientVacuaUnramifiedPlace
import Definitions.hex_c7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PairFixedVectorLatticeVacuumOffLevelsStatement
import Theorems.hex_7d.hex_6a.Thm_GlobalTheory_RawLift_vacFin_off


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), Laws R F → ∀ (i : Fin D.R.m) (t : T) (v : HeightOneSpectrum (𝓞 D.host.F)) (f : AE D), IsFinIdem D v f → (∀ P, P ∈ R.Pg ∨ P ∈ R.Q t → ∀ e f', IsPrimeIdem P e f' → f' ≠ f) → GlobalTheory.FinZeta.VacFin R.ψ (Vc D i) (Wc D i) v (R.vP i t) := by
  first | exact @GlobalTheory.RawLift.vacFin_off | exact GlobalTheory.RawLift.vacFin_off | (intros; apply GlobalTheory.RawLift.vacFin_off <;> assumption)
end _root_.GlobalTheory.T
