-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.TC.StepZero.up_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:19:12.674956+00:00
-- url     : https://prove2.me/submissions/9d988ae4-6c93-43ce-8298-31035858037b

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Definitions.hex_07.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LvSameZero
import Theorems.hex_54.hex_09.Thm_GlobalTheory_Mem_Col2_TC_StepZero_redN_rfl
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up
import Theorems.hex_d1.hex_23.Thm_GlobalTheory_LvT_StartTie_ForgetsFrames_up


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.StepZero
open GlobalTheory.LvT.StartTie
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
namespace GlobalTheory.Mem.Col2.TC.StepZero
theorem _root_.solution {d' d : DecoSet X.E n ST SG} (h : d' = d) (P : ST) (q : 𝓞 X.E) (x : TDat.Red d'.1.N P.1) :
    d'.up P q ((Quotient.out x : d'.1.N) : Fin n → X.E) = d.up P q ((Quotient.out (redN h P x) : d.1.N) : Fin n → X.E) := by
  subst h; rw [redN_rfl]
end GlobalTheory.Mem.Col2.TC.StepZero
