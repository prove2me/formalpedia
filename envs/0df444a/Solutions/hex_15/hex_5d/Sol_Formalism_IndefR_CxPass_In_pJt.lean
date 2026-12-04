-- Prove2me | solution 1 for Formalism.IndefR.CxPass.In.pJt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:23:19.014583+00:00
-- url     : https://prove2.me/submissions/d08c3431-45a7-4e44-9d24-9f9811b43966

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6c.hex_72.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassRep
import Theorems.hex_c9.hex_19.Thm_P2M_Formalism_IndefR_CxPass_PassRep_key_row__a4e58f0556a6
import Theorems.hex_1f.hex_ff.Thm_Formalism_IndefR_CxPass_PassRep_jt_spec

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
open Formalism.IndefR.CxPass.In
open Formalism.IndefR.CxPass.PassRep
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  (I : In K G Pl0 T m)
namespace Formalism.IndefR.CxPass.In
theorem _root_.solution : I.PJt := by
  intro s H b t
  obtain ⟨h1, h2⟩ := jt_spec I H.h2g b t
  refine ⟨h1, h2, fun x => ?_⟩
  apply cpt_injective I.A.fam.base.v0.embedding
  apply H.h2g.1
  exact ((jt_spec I H.h2g b I.A.fam.base.μ0).1 _).trans
    ((CxData.key_row I.X I.cr b (H.h2 b) (H.ratMu b) t x).trans
      ((h1 x).symm.trans (key_row' I.X I.cg false (fun t => (H.h2g.2 t).2) H.ratMug t _).symm))
end Formalism.IndefR.CxPass.In
