-- Prove2me | solution 1 for Formalism.L2.Col.ChainCounts.sum_basV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:23:51.984853+00:00
-- url     : https://prove2.me/submissions/ceaa5190-3402-4a01-a84c-fc8a688677a8

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Theorems.hex_f6.hex_21.Thm_Formalism_L2_Col_ChainCounts_qOf_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Formalism.L2.Col.ChainCounts
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Col.ChainCounts
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (N : ℕ) (e : ℕ → ℤ) (x : Sp E N) :
    ∑ l, (((qOf P : E) ^ e l.1)⁻¹ * x l) • basV (E := E) (qOf P) N e l = x := by
  have hq := qOf_ne_zero (E := E) P
  funext l''
  rw [Finset.sum_apply, Finset.sum_eq_single l'']
  · unfold basV
    rw [Pi.smul_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one]
    have h1 : (qOf P : E) ^ e l''.1 ≠ 0 := zpow_ne_zero _ hq
    field_simp
  · intro b _ hb
    unfold basV
    rw [Pi.smul_apply, Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hb), smul_zero, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h
end Formalism.L2.Col.ChainCounts
