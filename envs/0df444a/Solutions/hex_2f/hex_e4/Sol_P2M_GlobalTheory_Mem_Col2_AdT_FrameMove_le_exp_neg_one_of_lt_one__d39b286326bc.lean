-- Prove2me | solution 1 for P2M_GlobalTheory_Mem_Col2_AdT_FrameMove_le_exp_neg_one_of_lt_one__d39b286326bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:34:56.715838+00:00
-- url     : https://prove2.me/submissions/a6959f98-1771-41a7-b4b4-f0f37cc6a7d0

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_7f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicMatrixCongruenceBadPrimeIffCompletionStatement
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_32.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartTiedLevelChain
import Definitions.hex_b4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedInvMulLe
import Definitions.hex_84.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulSubOneLeOfValuation
import Definitions.hex_29.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartReadsAtClassGL
import Theorems.hex_2b.hex_dd.Thm_Formalism_L2_Th1_D_Pair_exp_log


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.AdT GlobalTheory.Mem.Col2.AdT.FrameMove
open GlobalTheory.Mem.Col2.LevFun GlobalTheory.Mem.Col2.Splice
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.Mem.Col2.AdT.FrameMove
theorem _root_.solution {γ : WithZero (Multiplicative ℤ)} (h : γ < 1) : γ ≤ WithZero.exp (-((1 : ℕ) : ℤ)) := by
  rcases eq_or_ne γ 0 with h0 | h0
  · rw [h0]; exact zero_le'
  rw [← WithZero.exp_log h0] at h ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  rw [WithZero.exp_le_exp]
  omega
end GlobalTheory.Mem.Col2.AdT.FrameMove
