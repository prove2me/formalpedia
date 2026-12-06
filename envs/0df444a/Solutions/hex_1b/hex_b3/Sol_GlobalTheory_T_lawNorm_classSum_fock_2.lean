-- Prove2me | solution 2 for GlobalTheory.T.lawNorm_classSum_fock
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:25:09.146577+00:00
-- url     : https://prove2.me/submissions/c3370e00-c05d-49f6-8e43-00f3efaadc9e

import Mathlib
import Definitions.hex_39.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawNormClassSumFock
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_37.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawNormClassSumFockStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_73.hex_80.Thm_GlobalTheory_Mem_Col2_GStep_lawNorm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {n : ℕ} (S : GStep E K n) (emb : ι → E →+* K) (σ : K →+* ℂ) (lam : ι → DomWeight n), FOk emb σ → S.Ok → ∀ h [Fintype S.Cl], S.LawNorm emb σ lam h := by
  first | exact @GlobalTheory.Mem.Col2.GStep.lawNorm | exact GlobalTheory.Mem.Col2.GStep.lawNorm | (intros; apply GlobalTheory.Mem.Col2.GStep.lawNorm <;> assumption)
end _root_.GlobalTheory.T
