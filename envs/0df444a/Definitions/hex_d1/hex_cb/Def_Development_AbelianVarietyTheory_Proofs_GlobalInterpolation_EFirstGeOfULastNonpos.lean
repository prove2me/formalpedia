-- Prove2me | Definitions.hex_d1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EFirstGeOfULastNonpos
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EFirstGeOfULastNonpos
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T01:21:13.803885+00:00
-- url     : https://prove2.me/theorems/d1cb2b3e-8d69-533e-9df8-49fbcc44a8d4
-- title:
--   EFirst Ge Of ULast Nonpos
-- statement:
--   Definitions and structural lemmas for EFirst Ge Of ULast Nonpos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EFirstGeOfULastNonpos.lean

import Mathlib
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_a8.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyThickCardLeCyclicOrder
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (tops)
noncomputable section
namespace GlobalTheory.LvT.WtSign
theorem m_pos (R : Ranks) : 0 < R.m := lt_of_lt_of_le (by norm_num) R.two_le_m
theorem k_pred_lt (R : Ranks) : R.k - 1 < R.k := by have := R.m_add_three_le_k; omega
def uLast {R : Ranks} (P : HCParam R) : ℚ := P.u ⟨R.k - 1, k_pred_lt R⟩
def eFirst {R : Ranks} (P : HCParam R) : ℚ := P.e ⟨0, m_pos R⟩
def SignLaw {R : Ranks} {ι : Type} (hc : ι → HCParam R) (top : ι → Prop) : Prop :=
  (∀ τ, top τ → uLast (hc τ) ≤ -(((R.k : ℚ) - 1) / 2)) ∧ ∀ τ, (R.k : ℚ) / 2 ≤ eFirst (hc τ)
variable {D : D7} {u : D.what₂.Word}
section Chosen
open GlobalTheory.Mem.Num
end Chosen
open GlobalTheory.Mem
def BaseSigns (B : Base) : Prop := SignLaw B.hc (· ∈ B.wts.tops)
def shift {R : Ranks} (P : HCParam R) (z : ℤ) : HCParam R where
  u i := P.u i + z
  v i := P.v i + z
  b j := P.b j - z
  e j := P.e j - z
  u_gt_v i := by linarith [P.u_gt_v i]
  v_gt_u i := by linarith [P.v_gt_u i]
  u_last_gt h h' := by linarith [P.u_last_gt h h']
  gap_be j := by linarith [P.gap_be j]
  gap_eb j h := by linarith [P.gap_eb j h]
  e_int j := (P.e_int j).elim fun y hy => ⟨y - z, by rw [hy]; push_cast; ring⟩
  u_half i := (P.u_half i).elim fun y hy => ⟨y + z, by rw [hy]; push_cast; ring⟩
  v_int i := (P.v_int i).elim fun y hy => ⟨y + z, by rw [hy]; push_cast; ring⟩
  b_int j := (P.b_int j).elim fun y hy => ⟨y - z, by rw [hy]; push_cast; ring⟩
end GlobalTheory.LvT.WtSign


