-- Prove2me | solution 1 for GlobalTheory.LevelForms.levelW_of_irr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T23:43:45.468936+00:00
-- url     : https://prove2.me/submissions/72a99705-3518-4f75-ac36-f2446ee1919c

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_51.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelTypeEigenfunctionOfLiftableElement
import Definitions.hex_26.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EOpEqAsAlgebraHom
import Theorems.hex_f1.hex_7e.Thm_GlobalTheory_LevelForms_eOp_idem_comm
import Theorems.hex_87.hex_37.Thm_GlobalTheory_LevelForms_levelW_of_idem
import Theorems.hex_45.hex_3c.Thm_Formalism_L2_DIV_idemOf_central
import Theorems.hex_7c.hex_b6.Thm_Formalism_L2_DIV_idemOf_mul_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Arith
open GlobalTheory GlobalTheory.LevelForms
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.LevelForms
theorem _root_.solution (R : RealDat D A Ks) (F : Face D A) (hX : ∀ χ ∈ A.X, IsAbsIrrChar χ) (hU : R.LUnif)
    (hW : R.models_HW) : R.LLevelW F :=
  levelW_of_idem R F hU hW
    (fun i => (eOp_idem_comm (R.FW i) _ (idemOf_mul_self A.X hX) (idemOf_central A.X hX)).1)
    fun i => (eOp_idem_comm (R.FW i) _ (idemOf_mul_self A.X hX) (idemOf_central A.X hX)).2
end GlobalTheory.LevelForms
