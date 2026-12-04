-- Prove2me | solution 1 for Formalism.IndefR.Links.analyticW_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:06:12.99015+00:00
-- url     : https://prove2.me/submissions/eecf110f-73cb-433f-9235-8c9d1f11835d

import Definitions.hex_1a.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExist
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_b5.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExistW
import Theorems.hex_63.hex_87.Thm_Formalism_IndefR_Links_models_args
import Theorems.hex_7a.hex_91.Thm_Formalism_IndefR_Links_chainW_exists
import Theorems.hex_59.hex_9e.Thm_Formalism_IndefR_Links_thPW_exists
import Theorems.hex_74.hex_fc.Thm_Formalism_IndefR_Links_kerYQ_exists
import Theorems.hex_76.hex_6e.Thm_Formalism_IndefR_Links_kerPQ_exists
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.WeilFull Formalism.IndefR.Fin Formalism.IndefR.Eqv
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {F : Face D A}
namespace Formalism.IndefR.Links
theorem _root_.solution (hI : Inputs D) (hX : IdemClass A) (hL : LiftsAt D A Ks F) (hF : SeedFacts D A Ks F)
    (Q : RealDat D A Ks → Prop)
    (hQ1 : ∀ R HX HV HE HW gE gW jX jV νY fdY ν0 fd0 νX fdX νV fdV νW fdW BV, Q R →
      Q (R.upd1 HX HV HE HW gE gW jX jV νY fdY ν0 fd0 νX fdX νV fdV νW fdW BV))
    (hQ3 : ∀ R ωY ωX vac vacX vY vX ItY ItX ioY ioX Th, Q R → Q (R.upd3 ωY ωX vac vacX vY vX ItY ItX ioY ioX Th))
    (hQ4 : ∀ R ωP vacP vP ioP thF thG, Q R → Q (R.upd4 ωP vacP vP ioP thF thG))
    (R : RealDat D A Ks) (h : R.Pre0 F) (hq : Q R) :
    ∃ R' : RealDat D A Ks, R'.Pre1 F ∧ R'.IsChainW ∧ R'.IsThPW ∧ R'.FullY ∧ R'.FullP ∧ Q R' := by
  obtain ⟨R1, p1, q1⟩ := models_args hI.measFD hI.measDef hI.fund hI.sp hI.lev hI.hc hI.schur hI.pet hI.sm hI.dim hI.act hX
    Q hQ1 R F h hq (hL R h)
  obtain ⟨R2, p2, k2, q2⟩ := kerYQ_exists hI hF Q hQ3 R1 p1 q1
  obtain ⟨R3, p3, c3, f3, q3⟩ := chainW_exists Q hQ3 R2 p2 k2 q2
  obtain ⟨R4, p4, c4, f4, k4, q4⟩ := kerPQ_exists hI hF Q hQ4 R3 p3 c3 f3 q3
  exact thPW_exists Q hQ4 R4 p4 c4 f4 k4 q4
end Formalism.IndefR.Links
