-- Prove2me | solution 1 for Formalism.L2.Col.twAn_deep_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T18:41:31.95122+00:00
-- url     : https://prove2.me/submissions/cafceb8f-299d-4f91-8752-6f5342b55f31

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Theorems.hex_9e.hex_37.Thm_Formalism_L2_Col_twAn_sum_valsQ
import Theorems.hex_3e.hex_77.Thm_Formalism_L2_Col_twAn_sumA
import Theorems.hex_75.hex_8a.Thm_Formalism_L2_Col_twAn_sumB
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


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
variable {E K : Type} [Field E] [CharZero E] [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace Formalism.L2.Col
theorem _root_.solution {q : ℕ} (hq : (q : E) ≠ 0) (hqK : (q : K) ≠ 0) (G : (ι → E) → K) {A0 B0 : ℕ}
    (hvan : ∀ A, A0 ≤ A → ∀ k : ι → ℕ, (∃ f, ¬ q ∣ k f) → G (fun f => twAnPhi q (A + 1) (k f)) = 0)
    (hinv : ∀ A B, B0 ≤ B → ∀ a b : ι → ℕ, G (fun f => twAnPhi q A (a f + q ^ (A + B) * b f)) = G (fun f => twAnPhi q A (a f)))
    {A B A' B' : ℕ} (hA : A0 ≤ A) (hB : B0 ≤ B) (hAA : A ≤ A') (hBB : B ≤ B') :
    (((q : K) ^ B')⁻¹) ^ Fintype.card ι * ∑ t ∈ Fintype.piFinset (fun _ : ι => LocE.valsQ E q A' B'), G t =
      (((q : K) ^ B)⁻¹) ^ Fintype.card ι * ∑ t ∈ Fintype.piFinset (fun _ : ι => LocE.valsQ E q A B), G t := by
  rw [twAn_sum_valsQ hq, twAn_sum_valsQ hq]
  have stepA : ∀ A'', A ≤ A'' → ∀ B'', ∑ k : ι → Fin (q ^ (A'' + B'')), G (fun f => twAnPhi q A'' (k f)) =
      ∑ k : ι → Fin (q ^ (A + B'')), G (fun f => twAnPhi q A (k f)) := by
    intro A'' hA'' B''
    induction A'', hA'' using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [← ih]
      have := twAn_sumA (B := B'') hq G (hvan n (le_trans hA hn))
      rw [show n + 1 + B'' = (n + 1) + B'' from rfl] at this
      exact this
  have stepB : ∀ B'', B ≤ B'' → (((q : K) ^ B'')⁻¹) ^ Fintype.card ι * ∑ k : ι → Fin (q ^ (A' + B'')), G (fun f => twAnPhi q A' (k f)) =
      (((q : K) ^ B)⁻¹) ^ Fintype.card ι * ∑ k : ι → Fin (q ^ (A' + B)), G (fun f => twAnPhi q A' (k f)) := by
    intro B'' hB''
    induction B'', hB'' using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [← ih]
      have h1 := twAn_sumB (A := A') (B := n) hq G (hinv A' n (le_trans hB hn))
      have h2 : ∑ k : ι → Fin (q ^ (A' + (n + 1))), G (fun f => twAnPhi q A' (k f)) =
          ∑ k : ι → Fin (q ^ (A' + n + 1)), G (fun f => twAnPhi q A' (k f)) := rfl
      rw [h2, h1, ← mul_assoc]
      congr 1
      rw [pow_succ, mul_inv, mul_pow, mul_assoc, ← mul_pow, inv_mul_cancel₀ hqK, one_pow, mul_one]
  rw [stepB B' hBB, stepA A' hAA B]
end Formalism.L2.Col
