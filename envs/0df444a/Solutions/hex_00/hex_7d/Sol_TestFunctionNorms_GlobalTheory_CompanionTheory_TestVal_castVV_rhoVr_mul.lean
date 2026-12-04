-- Prove2me | solution 1 for TestFunctionNorms.GlobalTheory.CompanionTheory.TestVal.castVV_rhoVr_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:44:54.012627+00:00
-- url     : https://prove2.me/submissions/528a3d47-ab97-44b3-b5d6-85ee4a1a025d

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_6e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfConjMemOfPow
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_77.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteInfinitePsiBounds
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TestFunctionNorms
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize GlobalTheory.CoefModel
open Formalism.UG
open scoped ComplexOrder
open TestFunctionNorms.GlobalTheory TestFunctionNorms.GlobalTheory.CompanionTheory TestFunctionNorms.GlobalTheory.CompanionTheory.TestVal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
namespace TestFunctionNorms.GlobalTheory.CompanionTheory.TestVal
theorem _root_.solution {n : ℕ} {lam lam' : D.what₂.Tau → DomWeight n} (e : lam' = lam) (fr γ : GL (Fin n) D.host.E)
    (v : VV D.what₂.LL lam) :
    rhoVr (labLL D) lam' fr (castVV e (rhoVr (labLL D) lam γ v)) = castVV e (rhoVr (labLL D) lam (fr * γ) v) := by
  subst e
  rw [map_mul]
  rfl
end TestFunctionNorms.GlobalTheory.CompanionTheory.TestVal
