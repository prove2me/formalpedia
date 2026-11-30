-- Prove2me | Definitions.hex_83.hex_c3.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_U6b
-- name    : SubsetSumPartialMatch_SubsetSum_L28Lib_U6b
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T03:20:54.29106+00:00
-- url     : https://prove2.me/theorems/83c3eebb-2f08-56bb-be85-57cdc528eb6a
-- title:
--   L28 library U6b: the whole program
-- statement:
--   The complete RAM program (prologue, phases A-C, epilogue), its determinism, and its Hoare specification: the output is $1,a+b$ for a pair of records with equal keys and $0/1$ sum, or $0$ if no such pair exists, with an explicit cost bound.
--
--   **Formalization Note** Infrastructure for the formal proof of Lemma 2.8 (recovering a solution from surviving records); sorry-free.
-- source:
--   Subset Sum via Partial Match, Lemma 2.8 (proof, p. 14) and Section 2 algorithm description (pp. 11-12)

import Mathlib
import Definitions.hex_17.hex_34.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_U6a
import Definitions.hex_06.hex_bb.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_U2b
section SMainE

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace SubsetSumPartialMatch.SubsetSum
namespace L28

def mainB (Q : Program) : Block := phA ;; phB ;; phC Q

section MainVT
variable {K : ℕ} {low : ℕ → ℤ}

theorem VT_main {Q : Program} (hQ : Deterministic Q) (Cq le re : ℝ) (hCq : 0 ≤ Cq)
    (hPMQ : ∀ (m : ℕ) (A : List (BinStr m)) (B : List (QueryStr m)), Even m → A.Nodup → B.Nodup →
      (∀ y ∈ B, 2 * (specified y).card = m) →
      Outputs Q blankTape (pmWords A B) (decisionWords (∃ x ∈ A, ∃ y ∈ B, Matches x y)) ∧
      CostWithin Q blankTape (pmWords A B)
        (Cq * (1 + (2 : ℝ) ^ (le * m) * A.length + (2 : ℝ) ^ (re * m) * B.length)))
    (inp : List ℤ) (n w NL NR : ℕ) (τ : ℤ) (V Wb : ℕ)
    (hL : inp.length = n + 6 + NL * n + NR * n) (hn : 1 ≤ n) (h2w : 2 * w ≤ n / 3)
    (hX1 : initMem inp 1 = n) (hX2 : initMem inp 2 = τ) (hXw : initMem inp (n + 3) = w)
    (hXNL : initMem inp (n + 5) = NL) (hXNR : initMem inp (n + 6) = NR)
    (hK : 8 * inp.length + 20 ≤ K) (hK' : 100 ≤ K) (hKC : 20 + NL + n < K)
    (hlowA : ∀ k, 1 ≤ k → k ≤ 9 → low (8 * inp.length - 1 + k) = initMem inp k)
    (hlowB : ∀ k, 10 ≤ k → k < 10 + inp.length → low k = initMem inp k)
    (hinp : ∀ k, (initMem inp k).natAbs ≤ V) (hV : 8 * inp.length + 20 ≤ V)
    (hSV : Ssh (initMem inp) n τ ≤ V)
    (hVM : 5 * Mof inp.length n (Ssh (initMem inp) n τ) * Mof inp.length n (Ssh (initMem inp) n τ) ≤ V)
    (hVW : wordLen (V : ℤ) ≤ Wb) (hW : 10 ≤ Wb)
    (hA1 : ∀ i < NL, ∀ u < n, |initMem inp (n + 7 + i * n + u)| ≤ 1)
    (hB1 : ∀ i < NR, ∀ u < n, |initMem inp (n + 7 + NL * n + i * n + u)| ≤ 1)
    (recL : ∀ i < NL, ∀ u < n / 3, initMem inp (n + 7 + i * n + u) = 0 ∨
      initMem inp (n + 7 + i * n + u) = 1)
    (recR : ∀ i < NR, ∀ u < n / 3, initMem inp (n + 7 + NL * n + i * n + u) = -1 ∨
      initMem inp (n + 7 + NL * n + i * n + u) = 0 ∨ initMem inp (n + 7 + NL * n + i * n + u) = 1)
    (hsuf : ∀ ia < NL, ∀ ib < NR, ∀ u, n / 3 ≤ u → u < n →
      initMem inp (n + 7 + ia * n + u) + initMem inp (n + 7 + NL * n + ib * n + u) = 0 ∨
      initMem inp (n + 7 + ia * n + u) + initMem inp (n + 7 + NL * n + ib * n + u) = 1)
    (hcnt : ∀ i < NR,
      ((Finset.range (n / 3)).filter fun u => initMem inp (n + 7 + NL * n + i * n + u) ≠ 0).card = w) :
    VT K low (mainB Q) (fun σ => σ 1 10 = inp.length ∧ σ 1 44 = 0 ∧ ∀ t, t ≠ 1 → ∀ i, σ t i = 0)
      (fun _ σ' => OutPost (initMem inp) n NL NR τ σ')
      (fun _ => costA K Wb inp.length n + (costB K Wb n w NL NR +
        costC K Wb n w NL NR Cq ((2 : ℝ) ^ (le * ((n / 3 - 2 * w + n / 3 : ℕ) : ℝ)))
        ((2 : ℝ) ^ (re * ((n / 3 - 2 * w + n / 3 : ℕ) : ℝ))))) := by
  refine VT_pt (fun σ₀ hσ₀ => ?_)
  refine VT_stepG (P₁ := fun σ => σ 1 10 = inp.length ∧ σ 1 44 = 0 ∧ ∀ t, t ≠ 1 → ∀ i, σ t i = 0)
    (VT_phA inp n w NL NR τ V Wb hL hn h2w hX1 hX2 hXw hXNL hXNR hK hK' hlowA hlowB hinp hV hSV
      hVW hW) hσ₀ (fun σA hA => ?_)
  obtain ⟨h2, hfr, hR, eI, eIR, eNK, eLB0, eRB0, eTAU, eNR⟩ := hA
  refine VT_stepG (P₁ := fun σ => σ = σA)
    (VT_phB (initMem inp) n w inp.length NL NR τ V Wb σA hn h2w hL (by omega) h2 hfr hR eI eIR
      eNK eLB0 eRB0 eTAU eNR hA1 hB1 recL recR hVM hVW hW) rfl (fun σC hC => ?_)
  obtain ⟨σ1, σ2, T, hfC, hnk, hfz, hz0, hCR⟩ := hC
  exact VT_phC hQ Cq le re hCq hPMQ (initMem inp) n w inp.length NL NR τ V Wb σA σ1 σ2 σC T hfC
    hnk hCR hz0 hfz hn h2w hL hA1 hB1 hsuf hcnt hKC hVM hVW hW

end MainVT

theorem opsB_noRand : ∀ os : List Op, (opsB os).NoRand
  | [] => Block.noRand_skip
  | o :: os => Block.NoRand.seq (by
      cases o
      · exact noRand_pSet _ _
      · exact noRand_pAdd _ _ _
      · exact noRand_pSub _ _ _
      · exact noRand_pMul _ _ _
      · exact noRand_pDiv _ _ _
      · exact noRand_pRd _ _ _
      · exact noRand_pWr _ _ _
      · exact noRand_pPhys _ _) (opsB_noRand os)

theorem mkCall_noRand (Q : Program) : (mkCall Q).NoRand := by
  simp only [mkCall, mapLoop, mapBody]; repeat (first
  | with_reducible exact opsB_noRand _ | with_reducible exact noRand_vCall _ _
  | with_reducible exact Block.noRand_skip
  | with_reducible exact noRand_pSet _ _ | with_reducible exact noRand_pAdd _ _ _
  | with_reducible exact noRand_pSub _ _ _ | with_reducible exact noRand_pMul _ _ _
  | with_reducible exact noRand_pDiv _ _ _ | with_reducible exact noRand_pMod _ _ _
  | with_reducible exact noRand_pRd _ _ _ | with_reducible exact noRand_pWr _ _ _
  | with_reducible exact noRand_pPhys _ _
  | with_reducible apply noRand_vFor | with_reducible apply noRand_vIte
  | with_reducible apply Block.NoRand.seq)
theorem passLoop_noRand : passLoop.NoRand := by
  simp only [passLoop, passBody, segA, segB, passInner, segApp, ksApp, dotLoop, dotBody, codeLoop,
    codeBody, mapLoop, mapBody]
  repeat (first
  | with_reducible exact opsB_noRand _ | with_reducible exact noRand_vCall _ _
  | with_reducible exact Block.noRand_skip
  | with_reducible exact noRand_pSet _ _ | with_reducible exact noRand_pAdd _ _ _
  | with_reducible exact noRand_pSub _ _ _ | with_reducible exact noRand_pMul _ _ _
  | with_reducible exact noRand_pDiv _ _ _ | with_reducible exact noRand_pMod _ _ _
  | with_reducible exact noRand_pRd _ _ _ | with_reducible exact noRand_pWr _ _ _
  | with_reducible exact noRand_pPhys _ _
  | with_reducible apply noRand_vFor | with_reducible apply noRand_vIte
  | with_reducible apply Block.NoRand.seq)
theorem phA_noRand : phA.NoRand := by
  simp only [phA, P_in, pcopy, pcopyBody, dotLoop, dotBody]; repeat (first
  | with_reducible exact opsB_noRand _ | with_reducible exact noRand_vCall _ _
  | with_reducible exact Block.noRand_skip
  | with_reducible exact noRand_pSet _ _ | with_reducible exact noRand_pAdd _ _ _
  | with_reducible exact noRand_pSub _ _ _ | with_reducible exact noRand_pMul _ _ _
  | with_reducible exact noRand_pDiv _ _ _ | with_reducible exact noRand_pMod _ _ _
  | with_reducible exact noRand_pRd _ _ _ | with_reducible exact noRand_pWr _ _ _
  | with_reducible exact noRand_pPhys _ _
  | with_reducible apply noRand_vFor | with_reducible apply noRand_vIte
  | with_reducible apply Block.NoRand.seq)
theorem phB_noRand : phB.NoRand := by
  unfold phB; exact (passLoop_noRand.seq ((opsB_noRand _).seq (passLoop_noRand.seq (opsB_noRand _))))
theorem bisLoop_noRand (Q : Program) : (bisLoop Q).NoRand :=
  noRand_vFor ((opsB_noRand _).seq ((mkCall_noRand Q).seq (opsB_noRand _)))
theorem grpLoop_noRand (Q : Program) : (grpLoop Q).NoRand :=
  noRand_vFor ((opsB_noRand _).seq ((mkCall_noRand Q).seq (opsB_noRand _)))
theorem sumLoop_noRand : sumLoop.NoRand := by simp only [sumLoop, sumBody]; repeat (first
  | with_reducible exact opsB_noRand _ | with_reducible exact noRand_vCall _ _
  | with_reducible exact Block.noRand_skip
  | with_reducible exact noRand_pSet _ _ | with_reducible exact noRand_pAdd _ _ _
  | with_reducible exact noRand_pSub _ _ _ | with_reducible exact noRand_pMul _ _ _
  | with_reducible exact noRand_pDiv _ _ _ | with_reducible exact noRand_pMod _ _ _
  | with_reducible exact noRand_pRd _ _ _ | with_reducible exact noRand_pWr _ _ _
  | with_reducible exact noRand_pPhys _ _
  | with_reducible apply noRand_vFor | with_reducible apply noRand_vIte
  | with_reducible apply Block.NoRand.seq)
theorem findLoop_noRand : findLoop.NoRand :=
  noRand_vFor ((opsB_noRand _).seq (sumLoop_noRand.seq (noRand_vIte Block.noRand_skip (opsB_noRand _))))
theorem phC_noRand (Q : Program) : (phC Q).NoRand :=
  (grpLoop_noRand Q).seq (noRand_vIte ((opsB_noRand _).seq ((bisLoop_noRand Q).seq ((opsB_noRand _).seq
    (findLoop_noRand.seq ((opsB_noRand _).seq sumLoop_noRand))))) (opsB_noRand _))
theorem mainB_noRand (Q : Program) : (mainB Q).NoRand :=
  phA_noRand.seq (phB_noRand.seq (phC_noRand Q))

def L28prog (Q : Program) : Block := (Block.straight proCode).seq ((mainB Q).seq (epiCode rN rZERO))

theorem nonJump_proCode : ∀ i ∈ proCode, i.NonJump := by
  simp [proCode, pro1, pro2a, pro2b, saveCode, Instr.NonJump]

theorem L28prog_det (Q : Program) : Deterministic (L28prog Q).toProgram := by
  refine Block.NoRand.toProgram ?_
  have hsub : ∀ k d, Instr.rand d ∉ subsFrom k := by
    intro k; induction k with
    | zero => simp [subsFrom]
    | succ k ih => intro d; simp [subsFrom, ih]
  have hlds : ∀ k d, Instr.rand d ∉ loadsUpTo k := by
    intro k; induction k with
    | zero => simp [loadsUpTo]
    | succ k ih => intro d; simp [loadsUpTo, ih]
  have hepi : (epiCode rN rZERO).NoRand := by
    unfold epiCode
    refine (Block.noRand_straight ?_).seq ((Block.NoRand.forDown (Block.noRand_straight ?_)).seq
      (Block.noRand_straight ?_))
    · intro d; simp [ldR, regAddr, epiSetup2]
    · intro d; simp [epiBody]
    · intro d hd
      simp only [List.mem_append] at hd
      rcases hd with (h | h) | h
      · simp [tailA1] at h
      · exact hsub 9 d h
      · exact hlds 10 d h
  have hpro : (Block.straight proCode).NoRand := Block.noRand_straight (by
    intro d; simp [proCode, pro1, pro2a, pro2b, saveCode])
  exact hpro.seq ((mainB_noRand Q).seq hepi)

theorem initMem_big (inp : List ℤ) (a : ℕ) (ha : inp.length < a) : initMem inp a = 0 := by
  cases a with
  | zero => omega
  | succ i => exact List.getD_eq_default _ _ (by omega)

theorem Kof_ge (L : ℕ) : 4096 ≤ Kof L := by
  unfold Kof; exact le_trans (by norm_num) (Nat.pow_le_pow_left (show 16 ≤ L + 16 by omega) 3)

theorem frameAddr_ge (K t i : ℕ) : K ≤ frameAddr K t i := by
  unfold frameAddr; exact Nat.le_add_right_of_le (Nat.le_mul_of_pos_left K (by omega))

theorem pro_ctx (inp : List ℤ) (hL : 2 ≤ inp.length) (Wi : ℕ)
    (hWi0 : ∀ k, 1 ≤ k → wordLen (initMem inp k) ≤ Wi + 1) :
    CtxM (Kof inp.length) (execs proCode blankTape (initConfig inp)).mem
        (execs proCode blankTape (initConfig inp)).mem ∧
      (Vm (Kof inp.length) (execs proCode blankTape (initConfig inp)).mem 1 10 = inp.length ∧
       Vm (Kof inp.length) (execs proCode blankTape (initConfig inp)).mem 1 44 = 0 ∧
       ∀ t, t ≠ 1 → ∀ i, Vm (Kof inp.length) (execs proCode blankTape (initConfig inp)).mem t i = 0) ∧
      (∀ k, 1 ≤ k → k ≤ 9 →
        (execs proCode blankTape (initConfig inp)).mem (8 * inp.length - 1 + k) = initMem inp k) ∧
      (∀ k, 10 ≤ k → k < 10 + inp.length →
        (execs proCode blankTape (initConfig inp)).mem k = initMem inp k) := by
  obtain ⟨h0, hm, -, -⟩ := pro_exec blankTape inp hL Wi hWi0
  generalize execs proCode blankTape (initConfig inp) = c at *
  generalize hK : Kof inp.length = K at *
  have hK8 : 8 * inp.length + 8 < K := hK ▸ Kof_gt inp.length
  have hK4 : 4096 ≤ K := hK ▸ Kof_ge inp.length
  have hfa : ∀ t i, t < K → t ≠ 1 ∨ i ≠ 10 → c.mem (frameAddr K t i) = 0 := by
    intro t i ht hti
    have hge := frameAddr_ge K t i
    have hne : frameAddr K t i ≠ 11 * K + 1 := by
      have e : 11 * K + 1 = frameAddr K 1 10 := by unfold frameAddr; ring
      rw [e, Ne, frameAddr_eq_iff ht (by omega)]; omega
    rw [hm _ (by omega), if_neg hne, if_neg (by omega)]
    exact initMem_big inp _ (by omega)
  refine ⟨⟨h0, by omega, fun _ _ _ => rfl⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · unfold Vm; rw [if_pos (by omega), show frameAddr K 1 10 = 11 * K + 1 by unfold frameAddr; ring,
      hm _ (by omega), if_pos rfl]
  · unfold Vm; rw [if_pos (by omega)]; exact hfa 1 44 (by omega) (by omega)
  · intro t ht i
    unfold Vm; split_ifs with h
    · exact hfa t i h (Or.inl ht)
    · rfl
  · intro k hk1 hk9
    rw [hm _ (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]
    congr 1; omega
  · intro k hk1 hk2
    rw [hm _ (by omega), if_neg (by omega), if_neg (by omega)]

def Cpro (L Wi : ℕ) : ℕ := 50 * (wordLen ((12 * Kof L : ℕ) : ℤ) + Wi + 30) ^ 2

def Cepi (K Wb n : ℕ) : ℕ := 3 * Pc K (wordLen ((n : ℕ) : ℤ)) + 3 * Pc K (wordLen ((0 : ℕ) : ℤ)) +
  8 * wordLen ((frameAddr K 0 10 : ℕ) : ℤ) + 300 +
  (n * (7 * wordLen (((n + 13) * K : ℕ) : ℤ) + 2 * Wb + 300 + forCost 7 4 n) + (adrLen 7 + 3)) +
  40 * (wordLen ((frameAddr K 0 9 : ℕ) : ℤ) + Wb + 100)

def OutRes (X : ℕ → ℤ) (n NL NR : ℕ) (τ : ℤ) (out : List ℤ) : Prop :=
  (∃ ia < NL, ∃ ib < NR, PairOK X n NL τ ia ib ∧
    out = 1 :: (List.range n).map (fun t => X (n + 7 + ia * n + t) + X (n + 7 + NL * n + ib * n + t))) ∨
  ((¬ ∃ ia < NL, ∃ ib < NR, PairOK X n NL τ ia ib) ∧ out = [0])

theorem epi_out (X : ℕ → ℤ) (n NL NR : ℕ) (τ : ℤ) (f : ℕ → ℤ) (σ : St)
    (hO : OutPost X n NL NR τ σ) (hf : ∀ i, f i = σ 0 i) :
    OutRes X n NL NR τ ((List.range (σ 0 0).toNat).map (fun i => f (i + 1))) := by
  obtain ⟨-, -, h | h⟩ := hO
  · obtain ⟨ia, hia, ib, hib, hp, e0, e1, es, -⟩ := h
    refine Or.inl ⟨ia, hia, ib, hib, hp, ?_⟩
    rw [e0, show ((n : ℤ) + 1).toNat = n + 1 by omega, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    congr 1
    · rw [hf, e1]
    · apply List.map_congr_left; intro t ht
      simp only [Function.comp, hf]; rw [show t + 1 + 1 = 2 + t by omega, es t (by simpa using ht)]
  · obtain ⟨hno, e0, e1, -⟩ := h
    refine Or.inr ⟨hno, ?_⟩
    rw [e0]; simp [hf, e1]

theorem spec_L28 {Q : Program} (hQ : Deterministic Q) (Cq le re : ℝ) (hCq : 0 ≤ Cq)
    (hPMQ : ∀ (m : ℕ) (A : List (BinStr m)) (B : List (QueryStr m)), Even m → A.Nodup → B.Nodup →
      (∀ y ∈ B, 2 * (specified y).card = m) →
      Outputs Q blankTape (pmWords A B) (decisionWords (∃ x ∈ A, ∃ y ∈ B, Matches x y)) ∧
      CostWithin Q blankTape (pmWords A B)
        (Cq * (1 + (2 : ℝ) ^ (le * m) * A.length + (2 : ℝ) ^ (re * m) * B.length)))
    (inp : List ℤ) (n w NL NR : ℕ) (τ : ℤ) (V Wb Wi : ℕ)
    (hWi0 : ∀ k, 1 ≤ k → wordLen (initMem inp k) ≤ Wi + 1)
    (hL : inp.length = n + 6 + NL * n + NR * n) (hn : 1 ≤ n) (h2w : 2 * w ≤ n / 3)
    (hX1 : initMem inp 1 = n) (hX2 : initMem inp 2 = τ) (hXw : initMem inp (n + 3) = w)
    (hXNL : initMem inp (n + 5) = NL) (hXNR : initMem inp (n + 6) = NR)
    (hinp : ∀ k, (initMem inp k).natAbs ≤ V) (hV : 8 * inp.length + 20 ≤ V)
    (hSV : Ssh (initMem inp) n τ ≤ V)
    (hVM : 5 * Mof inp.length n (Ssh (initMem inp) n τ) * Mof inp.length n (Ssh (initMem inp) n τ) ≤ V)
    (hVW : wordLen (V : ℤ) ≤ Wb) (hW : 10 ≤ Wb)
    (hA1 : ∀ i < NL, ∀ u < n, |initMem inp (n + 7 + i * n + u)| ≤ 1)
    (hB1 : ∀ i < NR, ∀ u < n, |initMem inp (n + 7 + NL * n + i * n + u)| ≤ 1)
    (recL : ∀ i < NL, ∀ u < n / 3, initMem inp (n + 7 + i * n + u) = 0 ∨
      initMem inp (n + 7 + i * n + u) = 1)
    (recR : ∀ i < NR, ∀ u < n / 3, initMem inp (n + 7 + NL * n + i * n + u) = -1 ∨
      initMem inp (n + 7 + NL * n + i * n + u) = 0 ∨ initMem inp (n + 7 + NL * n + i * n + u) = 1)
    (hsuf : ∀ ia < NL, ∀ ib < NR, ∀ u, n / 3 ≤ u → u < n →
      initMem inp (n + 7 + ia * n + u) + initMem inp (n + 7 + NL * n + ib * n + u) = 0 ∨
      initMem inp (n + 7 + ia * n + u) + initMem inp (n + 7 + NL * n + ib * n + u) = 1)
    (hcnt : ∀ i < NR,
      ((Finset.range (n / 3)).filter fun u => initMem inp (n + 7 + NL * n + i * n + u) ≠ 0).card = w) :
    Spec blankTape (L28prog Q) (fun c => c = initConfig inp)
      (fun _ c' => OutRes (initMem inp) n NL NR τ (outputOf c') ∧
        (c'.cost : ℝ) ≤ (Cpro inp.length Wi : ℝ) + (costA (Kof inp.length) Wb inp.length n +
          (costB (Kof inp.length) Wb n w NL NR +
          costC (Kof inp.length) Wb n w NL NR Cq ((2 : ℝ) ^ (le * ((n / 3 - 2 * w + n / 3 : ℕ) : ℝ)))
            ((2 : ℝ) ^ (re * ((n / 3 - 2 * w + n / 3 : ℕ) : ℝ))))) +
          (Cepi (Kof inp.length) Wb n : ℝ)) := by
  have hL2 : 2 ≤ inp.length := by omega
  obtain ⟨hctx, hG0, hlA, hlB⟩ := pro_ctx inp hL2 Wi hWi0
  have hpc := (pro_exec blankTape inp hL2 Wi hWi0).2.2.2
  generalize hc1 : execs proCode blankTape (initConfig inp) = c1 at *
  have hK4 : 4096 ≤ Kof inp.length := Kof_ge inp.length
  have hK8 : 8 * inp.length + 8 < Kof inp.length := Kof_gt inp.length
  have hKbig : 8 * inp.length + 20 ≤ Kof inp.length := by
    have h1 : 16 ^ 2 ≤ (inp.length + 16) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (inp.length + 16) * 16 ^ 2 ≤ (inp.length + 16) * (inp.length + 16) ^ 2 :=
      Nat.mul_le_mul_left _ h1
    have e : Kof inp.length = (inp.length + 16) * (inp.length + 16) ^ 2 := by unfold Kof; ring
    omega
  have hNLn : NL ≤ inp.length := by
    have := Nat.le_mul_of_pos_right NL hn; omega
  generalize hK' : Kof inp.length = K at *
  have hvm := VT_main (K := K) (low := c1.mem) hQ Cq le re hCq hPMQ inp n w NL NR τ V Wb hL hn h2w
    hX1 hX2 hXw hXNL hXNR hKbig (by omega) (by omega) hlA hlB hinp hV hSV hVM hVW hW hA1 hB1 recL
    recR hsuf hcnt
  unfold VT at hvm
  have hepi : Spec blankTape (epiCode rN rZERO)
      (fun c => CtxM K c1.mem c.mem ∧ OutPost (initMem inp) n NL NR τ (Vm K c.mem))
      (fun c c' => OutRes (initMem inp) n NL NR τ (outputOf c') ∧
        c'.cost ≤ c.cost + Cepi K Wb n) := by
    apply Spec.of_forall
    rintro c₀ - ⟨hctx0, hO⟩
    have hv : ∀ t i, t < K → c₀.mem (frameAddr K t i) = Vm K c₀.mem t i := fun t i ht =>
      Vm_frame c₀.mem i ht
    have hab : ∀ i, (Vm K c₀.mem 0 i).natAbs ≤ n + 1 := by
      obtain ⟨-, -, h | h⟩ := hO
      · obtain ⟨ia, hia, ib, hib, -, e0, e1, es, ez⟩ := h
        intro i
        rcases Nat.lt_or_ge i 2 with hi | hi
        · interval_cases i
          · rw [e0]; omega
          · rw [e1]; omega
        · rcases Nat.lt_or_ge i (n + 2) with hi' | hi'
          · obtain ⟨t, rfl⟩ : ∃ t, i = 2 + t := ⟨i - 2, by omega⟩
            rw [es t (by omega)]
            have a1 := hA1 ia hia t (by omega); have b1 := hB1 ib hib t (by omega)
            rw [abs_le] at a1 b1; omega
          · rw [ez i hi']; simp
      · obtain ⟨-, e0, e1, ez⟩ := h
        intro i
        rcases Nat.lt_or_ge i 2 with hi | hi
        · interval_cases i
          · rw [e0]; omega
          · rw [e1]; simp
        · rw [ez i hi]; simp
    have hℓ : ∃ ℓ : ℕ, Vm K c₀.mem 0 0 = ℓ ∧ ℓ ≤ n + 9 := by
      obtain ⟨-, -, h | h⟩ := hO
      · obtain ⟨ia, -, ib, -, -, e0, -⟩ := h
        exact ⟨n + 1, by rw [e0]; push_cast; rfl, by omega⟩
      · exact ⟨1, by rw [h.2.1]; rfl, by omega⟩
    obtain ⟨ℓ, eℓ, hℓn⟩ := hℓ
    have hfin : ∀ out, out = (List.range ℓ).map (fun i => c₀.mem (frameAddr K 0 (i + 1))) →
        OutRes (initMem inp) n NL NR τ out := by
      intro out hout
      have := epi_out (initMem inp) n NL NR τ (fun i => c₀.mem (frameAddr K 0 i)) (Vm K c₀.mem) hO
        (fun i => hv 0 i (by omega))
      rwa [eℓ, Int.toNat_natCast, ← hout] at this
    obtain ⟨eN, eZ, -⟩ := hO
    refine (spec_epiCode blankTape K rN rZERO n 0 ℓ Wb (by norm_num) (by norm_num) (by omega)
      (by omega) (by omega) hℓn).conseq ?_ ?_
    · rintro c - rfl
      refine ⟨hctx0.1, by rw [hv 1 rN (by omega)]; exact eN,
        by rw [hv 1 rZERO (by omega)]; simpa using eZ, by rw [hv 0 0 (by omega)]; exact eℓ,
        fun i _ => ?_⟩
      rw [hv 0 i (by omega)]; exact wl_le (le_trans (hab i) (by omega)) hVW
    · rintro c c' - - rfl ⟨hout, -, hcost⟩
      exact ⟨hfin _ hout, le_of_le_of_eq hcost (by unfold Cepi; ring)⟩
  have hpro : Spec blankTape (Block.straight proCode) (fun c => c = initConfig inp)
      (fun _ c' => c' = { c1 with pc := 0 }) :=
    (spec_straight blankTape proCode nonJump_proCode).conseq (fun _ _ _ => trivial)
      (fun c c' _ _ hc h => by rw [h, hc, hc1])
  refine (spec_seq hpro (spec_seq hvm hepi (fun c c' _ _ _ ⟨h1, h2, _⟩ => ⟨h1, h2⟩))
    (fun c c' _ _ _ h => by subst h; exact ⟨hctx, hG0⟩)).conseq (fun _ _ h => h) ?_
  rintro c c'' - - rfl ⟨c', -, rfl, c2, -, ⟨-, -, hk2⟩, hX, hk3⟩
  refine ⟨hX, ?_⟩
  have e1 : ({ c1 with pc := 0 } : Config).cost = c1.cost := rfl
  have hk3' : (c''.cost : ℝ) ≤ c2.cost + (Cepi K Wb n : ℝ) := by exact_mod_cast hk3
  have hpc' : (c1.cost : ℝ) ≤ (Cpro inp.length Wi : ℝ) := by
    unfold Cpro; rw [hK']; exact_mod_cast hpc
  rw [e1] at hk2
  linarith

end L28
end SubsetSumPartialMatch.SubsetSum

end SMainE


