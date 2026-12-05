-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.DiaRep.tr_one_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T11:48:32.933706+00:00
-- url     : https://prove2.me/submissions/f2f059d4-e500-434a-8258-8eac13937a9f

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_4a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondRepresentation
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_ff.hex_ab.Thm_GlobalTheory_Mem_Col2_Law_tr_one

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
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {n : ℕ}
  (S : GStep E K n) (emb : ι → E →+* K) (σ : K →+* ℂ)
theorem _root_.solution (b : S.β) (F : Fr emb σ n → ℂ) : S.tr emb σ b 1 F = F := by
  first
  | exact (GlobalTheory.Mem.Col2.Law.tr_one b F)
  | (intros; exact (GlobalTheory.Mem.Col2.Law.tr_one b F))
  | (apply GlobalTheory.Mem.Col2.Law.tr_one <;> first | assumption | infer_instance)
