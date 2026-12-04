-- Prove2me | Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneSubEwMem
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneSubEwMem
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T10:35:41.29292+00:00
-- url     : https://prove2.me/theorems/eddb5d5e-7b43-5bea-b099-08026fcfb074
-- title:
--   One Sub Ew Mem
-- statement:
--   Definitions and structural lemmas for One Sub Ew Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OneSubEwMem.lean

import Mathlib
import Definitions.hex_3f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OtherInstanceCharacterEqPsiSymmetricArgument
import Theorems.hex_f6.hex_1c.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_rank_eq
import Theorems.hex_28.hex_bf.Thm_Formalism_MainNotions_BridgeLemma_rank_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.SymChar.Resid
open GlobalTheory.Mem.SymFrame
variable {D : D7}
theorem rank_eq (D : D7) : D.R.r = D.R.k + 2 * D.R.rS + 1 := by
  unfold Ranks.r Ranks.rS
  obtain ⟨t, ht⟩ := D.R.m_even
  have := D.R.two_le_m
  omega
def posE (D : D7) (a : Fin D.R.rS) : Fin D.R.r := ⟨a.1, by have := rank_eq D; omega⟩
def posB (D : D7) (i : Fin D.R.k) : Fin D.R.r := ⟨D.R.rS + i.1, by have := rank_eq D; omega⟩
def posN (D : D7) (a : Fin D.R.rS) : Fin D.R.r :=
  ⟨if a.1 + 1 < D.R.rS then a.1 + 1 else D.R.rS + D.R.k, by have := rank_eq D; split_ifs <;> omega⟩
end GlobalTheory.Mem.SymChar.Resid


