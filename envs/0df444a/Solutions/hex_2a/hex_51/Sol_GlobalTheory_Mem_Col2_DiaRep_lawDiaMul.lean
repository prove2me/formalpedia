-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.DiaRep.lawDiaMul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T14:54:21.833863+00:00
-- url     : https://prove2.me/submissions/d0c56079-a665-472a-bfe0-5459b85c1382

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_4a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondRepresentation
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_da.hex_8c.Thm_GlobalTheory_Mem_Col2_Law_diaMul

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
theorem _root_.solution (h : J.Ok) : J.LawDiaMul emb σ := by
  first
  | exact (GlobalTheory.Mem.Col2.Law.diaMul h)
  | (intros; exact (GlobalTheory.Mem.Col2.Law.diaMul h))
  | (apply GlobalTheory.Mem.Col2.Law.diaMul <;> first | assumption | infer_instance)
