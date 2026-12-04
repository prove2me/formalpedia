-- Prove2me | solution 1 for Formalism.IndefR.CxPass.In3.majorant_at_base_eq_inner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:06:24.558912+00:00
-- url     : https://prove2.me/submissions/9a208600-5bbf-45cd-a3c7-c96f12ea9b9d

import Mathlib
import Definitions.hex_9f.hex_79.Def_Formalism_LocalToGlobal_IndefiniteReal_InBlock
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Definitions.hex_f4.hex_5e.Def_Formalism_LocalToGlobal_IndefiniteReal_MajorantAtBaseEqInnerOfPackage
import Theorems.hex_a2.hex_16.Thm_Formalism_IndefR_CxPass_In3_wf_g
import Theorems.hex_39.hex_4f.Thm_Formalism_IndefR_CxPass_In_majorant_at_base_eq_scaled_inner
import Theorems.hex_0b.hex_75.Thm_Formalism_IndefR_CxPass_In_wf_g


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
open Formalism.IndefR.CxPass.In3
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
  (I : In3 K G Pl0 I0 Ty T m)
variable {I}
namespace Formalism.IndefR.CxPass.In3
theorem _root_.solution {s : ℕ} (h : I.Hyp s) (x y : Fin I.Sg.D → K) :
    Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K (Fin I.Sg.D)) I.Sg.XE I.A3.fam3.base3.v0 x y =
      ⟪I.iCg (cpt I.A3.fam3.base3.v0.embedding x), I.iCg (cpt I.A3.fam3.base3.v0.embedding y)⟫_ℂ := by
  have e := majorant_at_base_eq_scaled_inner (prin I.X) I.cg false (wf_g h) h.h2g.1 (show (0 : ℝ) < 1 by norm_num) h.h4pos.1
    (fun j p v => h.h4pos.2.1 j _ p v) x y
  have e1 : (prin I.X).nP false = 1 := rfl
  rw [e1, inv_one, Complex.ofReal_one, one_mul] at e
  exact e
end Formalism.IndefR.CxPass.In3
