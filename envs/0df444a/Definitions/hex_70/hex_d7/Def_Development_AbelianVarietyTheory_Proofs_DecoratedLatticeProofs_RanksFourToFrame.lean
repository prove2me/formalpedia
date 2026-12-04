-- Prove2me | Definitions.hex_70.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RanksFourToFrame
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RanksFourToFrame
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:21:41.101265+00:00
-- url     : https://prove2.me/theorems/70d7eed1-21b2-5411-9512-9798246be73a
-- title:
--   Ranks Four To Frame
-- statement:
--   Definitions and structural lemmas for Ranks Four To Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RanksFourToFrame.lean

import Mathlib
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_0a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAtTypeAndOrd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
namespace GlobalTheory.AtTypeClosed
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
def ranksFour : Ranks where
  toFrame := Formalism.HC.cyclicFrame 2
  k := 8
  m := 4
  t := 17
  k_even := by decide
  m_even := by decide
  t_odd := by decide
  two_le_m := by decide
  m_add_three_le_k := by decide
  rank_add_five_le := by decide
  three_m_lt_t := by decide
  m_le_f := (by norm_num : 4 ≤ 2 * 2 ^ 2)
  f_le_k := (by norm_num : 2 * 2 ^ 2 ≤ 8)
  m_sq_le_N := by decide
section Gen
variable {X : Fields} {Pr : Primes X}
def powChars {m₀ : ℕ} (Ch : Chars X Pr (m₀ + 1)) (m : ℕ) : Chars X Pr m where
  psi0 := Ch.psi0
  chi j w := Ch.chi 0 w ^ (j.1 + 1)
  muVal _ := Ch.muVal 0
  etaVal := Ch.etaVal
def cstSym {R : Ranks} (Ch : Chars X Pr R.m) (SB : Finset (HeightOneSpectrum (𝓞 X.E))) : LocCst X SB :=
  { ciCst Ch SB (fun _ _ => 1) with sharp := true, A := R.m }
end Gen
end GlobalTheory.AtTypeClosed


