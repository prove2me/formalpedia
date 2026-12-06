-- Prove2me | solution 1 for Formalism.L2.Col.integral_delta_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:26:34.390762+00:00
-- url     : https://prove2.me/submissions/99a10d42-134a-453a-89f4-25fead5bd415

import Mathlib
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_36.hex_3b.Def_Formalism_LocalToGlobal_Columns_DiamondPreservesRamified
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Theorems.hex_de.hex_29.Thm_Formalism_L2_Col_Mu0H_good
import Theorems.hex_42.hex_5f.Thm_Formalism_L2_Col_finrank_MfV_pos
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
include hX
theorem solution (hPr : Pr.Ok) (hbig : 2 * X.f * R.k < Pr.g 0 - 1) (u : Pr.Word) :
    (colGSD W Ch u 0).intDel ≠ ⊥ := by
  intro h0
  have h1 := (Mu0H_good W Ch hX u).2.2
  have h2 : (Mu0H W Ch hX u).L = ⊥ := h0
  rw [h2] at h1
  have h3 := finrank_MfV_pos W Ch hX hPr hbig u
  have h4 : (⊤ : Submodule X.K (MfV W Ch u)) = ⊥ := by
    rw [← h1]
    simp
  rw [← finrank_top X.K (MfV W Ch u), h4, finrank_bot] at h3
  exact lt_irrefl _ h3
