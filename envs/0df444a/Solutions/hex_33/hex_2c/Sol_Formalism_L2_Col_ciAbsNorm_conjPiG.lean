-- Prove2me | solution 1 for Formalism.L2.Col.ciAbsNorm_conjPiG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:06:13.005362+00:00
-- url     : https://prove2.me/submissions/4d0e9133-c0c6-4741-8bfa-af0848afbbb0

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_b1.hex_0d.Thm_Formalism_L2_Col_Fields_Ok_rankQ
import Theorems.hex_39.hex_8e.Thm_Formalism_L2_Col_Fields_absNorm_conjO
import Theorems.hex_7d.hex_4f.Thm_Formalism_L2_Col_Fields_absNorm_nat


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
variable {X : Fields} {Pr : Primes X}
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (i : Fin 2) :
    Ideal.absNorm (Ideal.span {X.conjO (Pr.piG i)}) = Pr.g i ^ X.f := by
  have h1 : Ideal.absNorm (Ideal.span {Pr.piG i}) * Ideal.absNorm (Ideal.span {X.conjO (Pr.piG i)}) = Pr.g i ^ (2 * X.f) := by
    rw [← map_mul, Ideal.span_singleton_mul_span_singleton, hPr.piG_norm, X.absNorm_nat, hX.rankQ]
  rw [X.absNorm_conjO] at h1
  have h2 : Ideal.absNorm (Ideal.span {Pr.piG i}) ^ 2 = (Pr.g i ^ X.f) ^ 2 := by
    rw [sq, h1, ← pow_mul, mul_comm]
  rw [X.absNorm_conjO]
  exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) h2
end Formalism.L2.Col
