-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.chr_extTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:37:33.285482+00:00
-- url     : https://prove2.me/submissions/3859aa53-8f6f-4f99-af8b-c8ab08810130

import Mathlib
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
import Theorems.hex_8e.hex_0c.Thm_GlobalTheory_Mem_Col2_chrG_extTop
import Theorems.hex_c7.hex_f7.Thm_GlobalTheory_Mem_Col2_chrQ_extTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (cst : LocCst X (rowSG Pr sel mu)) (P : LevFam X.E X.K R.r Pr.vGs)
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (g : FrmG (rowTyG Ch P) (levQX R sel mu)) :
    ((topLev Ch sel mu cst P).levG R.m).chr (extTop Ch sel mu cst P g).2.1 *
      ((topLev Ch sel mu cst P).levQ R.m).chr (extTop Ch sel mu cst P g).2.2 = (stepX Ch sel mu P).chr () g := by
  rw [chrG_extTop, chrQ_extTop]
  rfl
end GlobalTheory.Mem.Col2
