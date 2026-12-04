-- Prove2me | solution 1 for Formalism.IndefR.CxPass.PassRep.rho_y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:23:47.372156+00:00
-- url     : https://prove2.me/submissions/15ffd083-c8fd-4a3a-b22b-12792159ae05

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6c.hex_72.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassRep
import Theorems.hex_31.hex_00.Thm_Formalism_IndefR_CxPass_PassRep_toF_act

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
theorem _root_.solution {s : ℕ} (H : I.Hyp s) (g : G) (x : Fin I.Sg.D → K) :
    ∃ y : Fin I.Sg.D → K, I.cg.toR I.X.zs false I.A.fam.base.μ0 y =
      (I.A.fam.R I.A.fam.base.μ0).r g (I.cg.toR I.X.zs false I.A.fam.base.μ0 x) := by
  have hZ : ∀ f ∈ I.X.zs.Z I.A.fam.base.μ0, (I.A.fam.R I.A.fam.base.μ0).r g f ∈ I.X.zs.Z I.A.fam.base.μ0 :=
    fun f hf => H.stable.1 _ (Sum.inr g) (Submodule.mem_map_of_mem hf)
  exact toF_act (I.A.fam.R I.A.fam.base.μ0) I.A.fam.X H.ok.irr (I.X.zs.Z I.A.fam.base.μ0) g hZ x
end Formalism.IndefR.CxPass.PassRep
