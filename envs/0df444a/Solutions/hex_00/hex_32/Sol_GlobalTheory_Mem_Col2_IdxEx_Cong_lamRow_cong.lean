-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.IdxEx.Cong.lamRow_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:29:54.689926+00:00
-- url     : https://prove2.me/submissions/352638ae-4db8-498f-91df-5f55fa647baf

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_5f.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeOneAddPrimeSmulEqOne
import Theorems.hex_19.hex_ed.Thm_GlobalTheory_Mem_Col2_IdxEx_Cong_entB_id
import Theorems.hex_24.hex_93.Thm_GlobalTheory_Mem_Col2_IdxEx_Cong_int_delta
import Theorems.hex_5c.hex_c2.Thm_GlobalTheory_Mem_Col2_IdxEx_Cong_lamGv_delta
import Theorems.hex_f1.hex_05.Thm_GlobalTheory_Mem_Col2_IdxEx_Cong_lamGvS_delta
import Theorems.hex_49.hex_23.Thm_GlobalTheory_Mem_Col2_IdxEx_Cong_lamQB_cong
import Theorems.hex_26.hex_cd.Thm_GlobalTheory_LastSteps_entB_add_smul
import Theorems.hex_ec.hex_35.Thm_GlobalTheory_LastSteps_entB_int
import Theorems.hex_50.hex_18.Thm_GlobalTheory_LastSteps_lamGvS_congr
import Theorems.hex_ae.hex_02.Thm_GlobalTheory_LastSteps_lamGv_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal GlobalTheory.Mem.Col2.IdxEx
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.IdxEx GlobalTheory.Mem.Col2.IdxEx.Cong
open GlobalTheory.LastSteps
namespace GlobalTheory.Mem.Col2.IdxEx.Cong
theorem _root_.solution : ∀ {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) {S : Set ℕ} (mu : Tup X.F X.E X.K S) (sharp : Bool) (j : ℕ) (P : HeightOneSpectrum (𝓞 X.E)), j < R.m → ∀ y : HomE X.E (R.N j + cOf R j) (R.N j + cOf R j), (∀ x ∈ lamYat (Pr := Pr) (R := R) j P, y x ∈ lamYat (Pr := Pr) (R := R) j P) → lamRow Ch mu sharp j P (LinearMap.id + (qOf P : X.E) • y) = 1 := by
  intro X Pr R Ch S mu sharp j P hj y hy
  have hN : R.N j + cOf R j = R.r + j * R.t := by
    unfold Ranks.N cOf Ranks.r
    rw [mul_add, mul_one]
    omega
  have hk : R.k ≤ R.N j := Nat.le_add_right _ _
  have hr : R.k ≤ R.r := by
    unfold Ranks.r
    omega
  unfold lamYat at hy
  unfold lamRow
  by_cases hP : P ∈ Pr.vGs
  · rw [if_pos hP] at hy ⊢
    have hZ := entB_int R.k (x := y) hy
    have hM : ∀ p p', p < R.r + j * R.t → p' < R.r + j * R.t →
        LocE.entB (qOf P) R.k (cOf R j) (R.N j) (cOf R j) (R.N j) (fun i => i + 1) (fun i => i + 1)
          (LinearMap.id : HomE X.E (R.N j + cOf R j) (R.N j + cOf R j)) p p' = if p = p' then 1 else 0 :=
      fun p p' h h' => entB_id _ hk _ (hN ▸ h) (hN ▸ h')
    split_ifs
    · unfold LocE.lamGBS
      rw [entB_add_smul, lamGvS_congr _ _ (int_delta hM) hZ, lamGvS_delta _ _ hr hM]
    · unfold LocE.lamGB
      rw [entB_add_smul, lamGv_congr _ _ (int_delta hM) hZ, lamGv_delta _ _ hM]
  · rw [if_neg hP] at hy ⊢
    exact lamQB_cong _ _ _ _ hy
end GlobalTheory.Mem.Col2.IdxEx.Cong
