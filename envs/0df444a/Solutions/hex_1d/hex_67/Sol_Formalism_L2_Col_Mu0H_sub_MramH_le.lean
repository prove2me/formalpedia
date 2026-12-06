-- Prove2me | solution 1 for Formalism.L2.Col.Mu0H_sub_MramH_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:41:00.342563+00:00
-- url     : https://prove2.me/submissions/852b37e5-eef6-4e22-a648-5948a27ada80

import Mathlib
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_36.hex_3b.Def_Formalism_LocalToGlobal_Columns_DiamondPreservesRamified
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Theorems.hex_70.hex_87.Thm_Formalism_L2_Col_MramH_mu
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField ComplexOrder IsDedekindDomain
open scoped Matrix Kronecker
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.DIV Formalism.LFunctionChainParameters.LLcv
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m) (hX : X.Ok)
theorem solution (hPr : Pr.Ok) (hbig : 2 * X.f * R.k < Pr.g 0 - 1) (u : Pr.Word) (hT : 2 < Pr.T u) :
    (Mu0H W Ch hX u).mu - (MramH W Ch hX u).mu ≤ (X.f : ℝ) := by
  rw [MramH_mu W Ch hX hPr hbig u hT]
  have hT' : (3 : ℝ) ≤ Pr.T u := by exact_mod_cast (hT : 3 ≤ Pr.T u)
  have hlog : Real.log ((Pr.T u : ℝ) - 1) ≤ (Pr.T u : ℝ) - 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (Pr.T u : ℝ) - 1 by linarith)
    linarith
  have hpos : (0 : ℝ) < (Pr.T u : ℝ) - 2 := by linarith
  have hf : (0 : ℝ) ≤ X.f := Nat.cast_nonneg _
  have : (X.f : ℝ) * Real.log ((Pr.T u : ℝ) - 1) / ((Pr.T u : ℝ) - 2) ≤ X.f := by
    rw [div_le_iff₀ hpos]
    nlinarith
  linarith
