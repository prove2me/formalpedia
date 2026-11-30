-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.T0.emb_pow_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:43:09.593406+00:00
-- url     : https://prove2.me/submissions/6d32d6f9-3028-47eb-8c14-d7aef70be3e6

import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_dd.hex_aa.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ThetaLeMsupOfSetC
import Theorems.hex_9a.hex_2a.Thm_Formalism_MainNotions_Gaps_T0_emb_mono
import Theorems.hex_81.hex_cb.Thm_Formalism_MainNotions_Gaps_T0_msup_pow_mul_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain
namespace Formalism.MainNotions.Gaps.T0
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
private lemma smul_le_lemma_2 {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {M N P Q : Submodule R A} (h1 : M ≤ P) (h2 : N ≤ Q) : M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ hm _ hn => Submodule.mul_mem_mul (h1 hm) (h2 hn)
private lemma spow_le_lemma {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {M N : Submodule R A} (h : M ≤ N) (n : ℕ) : M ^ n ≤ N ^ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact smul_le_lemma_2 ih h
end Formalism.MainNotions.Gaps.T0
end
end

set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.T0
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace Formalism.MainNotions.Gaps.T0
theorem _root_.solution (X : PJ D B P j) (wL w : WeightFamilies.Wt D j) (n : ℕ)
    {NL : Submodule (𝓞 B.KO) (B.Cusp j wL)} {N : Submodule (𝓞 B.KO) (B.Cusp j w)}
    (hL : NL ≤ B.Mlat j wL) (hN : N ≤ B.Mlat j w) :
    X.emb wL NL ^ n * X.emb w N ≤ X.Msup (wadd (wsmul n wL) w) :=
  (smul_le_lemma_2 (spow_le_lemma (emb_mono X wL hL) n) (emb_mono X w hN)).trans
    (msup_pow_mul_le X wL n w)
end Formalism.MainNotions.Gaps.T0
