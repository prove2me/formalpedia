-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.DiaRep.lawDiaMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:41:17.268237+00:00
-- url     : https://prove2.me/submissions/97e0725d-b4e3-4cb3-a831-d1cf47ab327e

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_4a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondRepresentation
import Theorems.hex_3b.hex_4b.Thm_GlobalTheory_Mem_Col2_DiaRep_diaLin_apply
import Theorems.hex_84.hex_c1.Thm_GlobalTheory_Mem_Col2_DiaRep_evPt_diaLin
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_2c.hex_f0.Thm_Formalism_L2_Col_DecoSet_dia_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.DiaRep
set_option linter.unusedSectionVars false
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {R : Ranks}
  {I : ChainIn E K ι R} (J : AtIn I) (emb : ι → E →+* K) (σ : K →+* ℂ)
namespace GlobalTheory.Mem.Col2.DiaRep
theorem _root_.solution (h : J.Ok) : J.LawDiaMul emb σ := by
  intro P a b
  refine LinearMap.ext fun φ => funext fun c => ?_
  rw [Module.End.mul_apply, diaLin_apply, diaLin_apply, evPt_diaLin J emb σ h, ← (h.lev 0).dia_mul, mul_comm b a]
end GlobalTheory.Mem.Col2.DiaRep
