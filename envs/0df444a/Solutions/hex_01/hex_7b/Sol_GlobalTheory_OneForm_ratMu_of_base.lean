-- Prove2me | solution 1 for GlobalTheory.OneForm.ratMu_of_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:48:53.595485+00:00
-- url     : https://prove2.me/submissions/c074c3f6-fe59-4689-a455-35208114c1d7

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_bc.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalInducedCharacter
import Definitions.hex_22.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalIdempotentCharacters
import Definitions.hex_20.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneVectorOfMultiplicityOne
import Theorems.hex_c6.hex_32.Thm_GlobalTheory_OneForm_imageLe_of_type
import Theorems.hex_24.hex_a8.Thm_GlobalTheory_OneForm_imageLe_of_rat
import Theorems.hex_ce.hex_5b.Thm_GlobalTheory_OneForm_rat_of_imageLe
import Theorems.hex_f2.hex_69.Thm_GlobalTheory_OneForm_OneVector_ne_zero
import Theorems.hex_e2.hex_db.Thm_GlobalTheory_OneForm_imageLe_face
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.OneForm
open Formalism.BasicNotions Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.OneForm
theorem _root_.solution {s : ℕ} (hOk : A.fam.Ok s) (R : RealDat D A Ks) (F F' : Face D A) (b : Bool)
    (hM : OneVector A.X F.P0 F.ψ0) (heq : ThetaEquivariant (R.toCx F) (R.gEx F))
    (h2 : (R.toCx F).H2 F.cr false) (h2' : (R.toCx F').H2 F'.cr b) (hr : (R.toCx F).RATmu F.cr false) :
    (R.toCx F').RATmu F'.cr b :=
  rat_of_imageLe (R.toCx F') F'.P0 F'.ψ0 F'.P1 F'.ψ1 F'.Dc F'.Sp F'.Zsc b h2' fun P ψ =>
    imageLe_face R F F' P ψ (imageLe_of_type hOk.irr (R.toCx F) (R.gEx F) heq F.P0 F.ψ0 hM.ne_zero
      (imageLe_of_rat (R.toCx F) F.P0 F.ψ0 F.P1 F.ψ1 F.Dc F.Sp F.Zsc h2 hr) P ψ)
end GlobalTheory.OneForm
