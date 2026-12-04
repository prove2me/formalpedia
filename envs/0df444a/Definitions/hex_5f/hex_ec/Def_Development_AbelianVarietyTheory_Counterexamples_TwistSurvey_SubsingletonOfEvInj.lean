-- Prove2me | Definitions.hex_5f.hex_ec.Def_Development_AbelianVarietyTheory_Counterexamples_TwistSurvey_SubsingletonOfEvInj
-- name    : Development_AbelianVarietyTheory_Counterexamples_TwistSurvey_SubsingletonOfEvInj
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T15:42:34.862965+00:00
-- url     : https://prove2.me/theorems/5fec2e24-6085-5706-9ff6-db32657e6d9b
-- title:
--   Subsingleton Of Ev Inj
-- statement:
--   Definitions and structural lemmas for Subsingleton Of Ev Inj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/TwistSurvey/SubsingletonOfEvInj.lean

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.EvalInj
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F)
noncomputable def junkModel {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) :
    RealDat D A Ks :=
  { R with
    HW := fun _ _ => ⟨ℂ, 0⟩
    gW := fun _ _ => 1
    thG := fun _ _ => 0
    FW := fun i =>
      { WK := (R.FW i).WK, Pt := (R.FW i).Pt, nrm := (R.FW i).nrm, nrm_nonneg := (R.FW i).nrm_nonneg,
        nrm_zero := (R.FW i).nrm_zero, nrm_add := (R.FW i).nrm_add, nrm_smul := (R.FW i).nrm_smul,
        towKs := (R.FW i).towKs, ρ := (R.FW i).ρ, chi := (R.FW i).chi, j := fun _ => 0 } }
end GlobalTheory.EvalInj


