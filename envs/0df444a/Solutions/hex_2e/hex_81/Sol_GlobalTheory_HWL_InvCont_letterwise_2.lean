-- Prove2me | solution 2 for GlobalTheory.HWL.InvCont.letterwise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:24:43.160531+00:00
-- url     : https://prove2.me/submissions/1da9e819-f126-4746-b54b-e066c5802cfa

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeomSumOneAddPrime
import Definitions.hex_1b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfConstantCoeffZero
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicFrobeniusSystemContinuationOpenDiscStatement
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_1e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormCoeAlgebraMap
import Definitions.hex_22.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasisConvergingOpenDisc
import Theorems.hex_da.hex_cb.Thm_GlobalTheory_HWL_InvCont_conv_XX_pow_mul
import Theorems.hex_62.hex_d2.Thm_GlobalTheory_HWL_InvCont_logS_const
import Theorems.hex_8c.hex_25.Thm_GlobalTheory_HWL_InvCont_logS_deriv
import Theorems.hex_59.hex_c4.Thm_GlobalTheory_HWL_InvCont_exists_logS_div
import Theorems.hex_e9.hex_52.Thm_GlobalTheory_HWL_InvCont_map_QQ
import Theorems.hex_16.hex_01.Thm_GlobalTheory_HWL_InvCont_letter_formal
import Theorems.hex_93.hex_44.Thm_GlobalTheory_HWL_InvCont_mul_letter
import Theorems.hex_25.hex_3d.Thm_GlobalTheory_HWL_InvCont_one_letter
import Theorems.hex_a7.hex_53.Thm_GlobalTheory_HWL_InvCont_to_letters
import Theorems.hex_98.hex_25.Thm_GlobalTheory_Cyc_exists_invariant_basis
import Theorems.hex_68.hex_1d.Thm_GlobalTheory_T_cyclotomicFrobenius_system_continuation_open_disc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.InvCont
variable {l : ℕ} [Fact l.Prime] {LL : FinExt l}
set_option maxHeartbeats 1000000
namespace GlobalTheory.HWL.InvCont
theorem _root_.solution (s r n m m' : ℕ) [NeZero n] (hs : 1 ≤ s) (h2 : l = 2 → 2 ≤ s) {I : Type} [CommGroup I]
    (c : I → ℤ_[l]ˣ) (i₀ : I) (hu : ‖(c i₀ : ℤ_[l]) - 1‖ = (l : ℝ) ^ (-(s : ℤ))) (Q : LetA ↥(OL LL) n)
    (hQ : ∀ k, Q k = QQ l ↥(OL LL) s) (Gm : I → Matrix (Fin r) (Fin r) (LetA ↥(OL LL) n))
    (Pm Pm' : Matrix (Fin r) (Fin r) (LetA ↥(OL LL) n))
    (hmul : ∀ g h, Gm (g * h) = Gm g * (Gm h).map (letγ (act l ↥(OL LL) (c g))))
    (h0 : ∀ g i j k, constantCoeff (Gm g i j k) = if i = j then 1 else 0)
    (hP : Pm * Pm' = Q ^ m' • (1 : Matrix (Fin r) (Fin r) (LetA ↥(OL LL) n)))
    (hGP : (letγ (act l ↥(OL LL) (c i₀)) Q ^ m) • (Pm * (Gm i₀).map (letφ (phi l ↥(OL LL)))) =
      (Q ^ m) • (Gm i₀ * Pm.map (letγ (act l ↥(OL LL) (c i₀))))) :
    ∃ (U V : Matrix (Fin r) (Fin r) (LetA ↥LL.1 n)), U * V = 1 ∧
      (∀ i j k, constantCoeff (U i j k) = if i = j then 1 else 0) ∧
      (∀ i j k, Conv (logS LL ^ (m + m') * U i j k) ∧ Conv (logS LL ^ (m + m') * V i j k)) ∧
      (∀ g, (Gm g).map toLL * U.map (fun a k => act l ↥LL.1 (c g) (a k)) = U) ∧
      ∃ Cm : Matrix (Fin r) (Fin r) (ZMod n → ↥LL.1),
        Pm.map toLL * U.map (fun a k => phi l ↥LL.1 (a (k - 1))) =
          (toLL Q ^ m) • (U * Cm.map (fun c k => C (c k))) := by
  have hG0 : ∀ g k, ((Gm g).map (· k)).map constantCoeff = 1 := fun g k => by
    ext1 i j; rw [Matrix.map_apply, Matrix.map_apply, h0, Matrix.one_apply]
  obtain ⟨e1, e2, e3⟩ := to_letters s r n m m' (fun g => (c g : ℤ_[l])) i₀ Q hQ Gm Pm Pm' hmul hP hGP
  choose U V hUV hU0 hGU hU hconv using fun k =>
    exists_invariant_basis l LL s r (c i₀) hs h2 hu ((Gm i₀).map (· k)) (hG0 i₀ k)
  obtain ⟨hinv, A, B, hA, hB, hV⟩ := letter_formal (L := ↥LL.1) s r n m m' hs
    (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero) (fun g => (c g : ℤ_[l])) i₀
    (fun g k => (Gm g).map (· k)) (fun k => Pm.map (· k)) (fun k => Pm'.map (· k)) hG0 e1 e2 e3 U V hUV hU0 hGU hU
  obtain ⟨τ, hτ⟩ := exists_logS_div (LL := LL) s
  have hρ : (0 : ℝ) < (l : ℝ) ^ (-((s : ℝ) + 1 / ((l : ℝ) - 1))) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.2 (Fact.out : l.Prime).pos) _
  have c1 := GlobalTheory.T.cyclotomicFrobenius_system_continuation_open_disc l LL s r n (m + m') hs _ τ logS_const logS_deriv hτ U _ B _ hρ hB
    (fun k i j => (hconv k i j).1)
  have c2 := GlobalTheory.T.cyclotomicFrobenius_system_continuation_open_disc l LL s r n (m + m') hs _ τ logS_const logS_deriv hτ (fun k => (V k).transpose)
    _ (fun k => (A k).transpose) _ hρ hV (fun k i j => (hconv k j i).2)
  refine ⟨Matrix.of fun i j k => U k i j, Matrix.of fun i j k => V k i j, ?_, fun i j k => ?_,
    fun i j k => ?_, fun g => ?_, Matrix.of fun i j k => A k i j, ?_⟩
  · ext1 i j
    funext k
    rw [mul_letter]
    exact (congrFun (congrFun (hUV k) i) j).trans (one_letter i j k)
  · exact (congrFun (congrFun (hU0 k) i) j).trans Matrix.one_apply
  · rw [← hτ, mul_pow, mul_assoc, mul_assoc]
    exact ⟨conv_XX_pow_mul s _ (c1 k i j), conv_XX_pow_mul s _ (c2 k j i)⟩
  · ext1 i j
    funext k
    rw [mul_letter]
    exact congrFun (congrFun (hinv g k) i) j
  · ext1 i j
    funext k
    rw [Matrix.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.pow_apply, mul_letter, mul_letter, toLL, hQ, map_QQ]
    exact congrFun (congrFun (hA k) i) j
end GlobalTheory.HWL.InvCont
