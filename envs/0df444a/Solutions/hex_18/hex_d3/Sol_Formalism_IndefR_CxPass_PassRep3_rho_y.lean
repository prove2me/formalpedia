-- Prove2me | solution 1 for Formalism.IndefR.CxPass.PassRep3.rho_y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T17:41:23.635349+00:00
-- url     : https://prove2.me/submissions/cfe6063e-99c9-46da-a2e2-2a26f6b27091

import Mathlib
import Definitions.hex_9f.hex_79.Def_Formalism_LocalToGlobal_IndefiniteReal_InBlock
import Definitions.hex_6c.hex_72.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassRep
import Definitions.hex_8d.hex_66.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoSpec
import Theorems.hex_31.hex_00.Thm_Formalism_IndefR_CxPass_PassRep_toF_act
import Theorems.hex_b1.hex_42.Thm_Formalism_L2_Indef_IndefLink2_toR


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
open Formalism.IndefR.CxPass.PassRep3
open Formalism.IndefR.CxPass.PassRep
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
  (I : In3 K G Pl0 I0 Ty T m)
namespace Formalism.IndefR.CxPass.PassRep3
theorem _root_.solution {s : ℕ} (H : I.Hyp s) (g : G) (x : Fin I.Sg.D → K) :
    ∃ y : Fin I.Sg.D → K, I.cg.toR I.X.zs false I.A3.fam3.base3.μ0 y =
      (I.A.fam.R I.A3.fam3.base3.μ0).r g (I.cg.toR I.X.zs false I.A3.fam3.base3.μ0 x) := by
  have hX := H.ok.ok2.irr
  have hZ : ∀ f ∈ I.X.zs.Z I.A3.fam3.base3.μ0,
      (I.A.fam.R I.A3.fam3.base3.μ0).r g f ∈ I.X.zs.Z I.A3.fam3.base3.μ0 := fun f hf =>
    H.stable.1 _ (Sum.inr g) (Submodule.mem_map_of_mem hf)
  exact PassRep.toF_act (I.A.fam.R I.A3.fam3.base3.μ0) I.A.fam.X hX (I.X.zs.Z I.A3.fam3.base3.μ0) g hZ x
end Formalism.IndefR.CxPass.PassRep3
