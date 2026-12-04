-- Prove2me | solution 1 for Formalism.IndefR.CxPass.PassRep.jt_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:06:13.800472+00:00
-- url     : https://prove2.me/submissions/0d5b3c32-3bf9-41fb-ab59-06e8802db679

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6c.hex_72.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassRep
import Theorems.hex_2d.hex_31.Thm_Formalism_IndefR_CxPass_PassRep_relK
import Theorems.hex_11.hex_72.Thm_Formalism_IndefR_CxPass_PassRep_iC_cpt
import Theorems.hex_b9.hex_43.Thm_Formalism_IndefR_CxPass_PassRep_sub_lvl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.IndefR.CxPass.PassRep
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  (I : In K G Pl0 T m)
namespace Formalism.IndefR.CxPass.PassRep
theorem _root_.solution (h2g : PrincipalInjectiveCommonRange I.A I.X (P1 := I.P1) (ψ1 := I.ψ1) (Dc := I.Dc) (Sp := I.Sp) (Zsc := I.Zsc)) (b : Bool) (t : I.A.fam.base.Tup) :
    (∀ x, I.X.iC I.cg false t (cpt I.A.fam.base.v0.embedding ((I.Jt b t).mulVec x)) =
      I.X.iC I.cr b t (cpt I.A.fam.base.v0.embedding x)) ∧
    ∀ x, I.cg.toR I.X.zs false t ((I.Jt b t).mulVec x) = I.cr.toR I.X.zs b t x := by
  have hinj : Function.Injective (I.X.iC I.cg false t) := (h2g.2 t).1
  have h1 : ∀ x, I.X.iC I.cg false t (cpt I.A.fam.base.v0.embedding ((I.Jt b t).mulVec x)) =
      I.X.iC I.cr b t (cpt I.A.fam.base.v0.embedding x) :=
    (relK _ (I.X.iC I.cg false t) (I.X.iC I.cr b t) hinj fun x => by
      obtain ⟨y, hy⟩ := sub_lvl I b t x
      exact ⟨y, by rw [iC_cpt, iC_cpt, hy]⟩).2
  refine ⟨h1, fun x => ?_⟩
  obtain ⟨y, hy⟩ := sub_lvl I b t x
  have e : (I.Jt b t).mulVec x = y := by
    apply cpt_injective I.A.fam.base.v0.embedding
    apply hinj
    rw [h1, iC_cpt, iC_cpt, hy]
  rw [e, hy]
end Formalism.IndefR.CxPass.PassRep
