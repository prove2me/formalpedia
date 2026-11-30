-- Prove2me | Definitions.hex_cb.hex_37.Def_KCF_BSD_6
-- name    : KCF_BSD_6
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T11:22:26.074877+00:00
-- url     : https://prove2.me/theorems/cb37265a-e053-5d30-a340-aaddec4a4bc6
-- title:
--   List bootstrap (Theorem 5.1), continuation part 6
-- statement:
--   Continuation part 6 of 8 of the machine-checked proof of the list-to-list bootstrap (Theorem 5.1, Algorithm 2), following `KCF_BSB_1`–`KCF_BSB_4`. This part contains the success-probability bound for every trial of the repetition loop on one instance.
--
--   Together with the earlier parts, these files prove that, given a bounded-degree list-colouring solver running in $O^*(C^n)$ time with $C<2$, a two-block solver running in $O^*(2^{n-|A_Q|}+2^{n-|B_R|})$ time, and a seed solver running in $O^*(C_S^n)$ time with $C_S<2$, there is $\varepsilon>0$ such that $k$-list colouring is decided by a randomized RAM program in $O^*((2-\varepsilon)^n)$ time with one-sided error $e^{-n}$.
--
--   **Formalization Note** Programs are programs of the integer RAM `CongruencyTU`; this file bundles definitions with the supporting lemmas they need and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 5.2, proof of Theorem 5.1 (General bootstrap), pp. 22-24, and Algorithm 2

import Mathlib
import Definitions.hex_1a.hex_38.Def_KCF_BSD_5

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

set_option maxHeartbeats 8000000 in
theorem inst_TR (k Δ₁ r D0 L1 bb R0 n0 Dg Q1 d C' cp Dl m0 c0 : ℕ) (β₀ CS cS C1 q0 : ℝ) (PS PL PT : Program)
    (pS qS pL qL pT qT : Polynomial ℕ) (I : ListInstance) (hI : MaxListLE k I)
    (hk : 3 ≤ k) (hβ₀ : 0 < β₀) (hr1 : 1 ≤ r) (hbb1 : 1 ≤ bb) (hbb : bb ≤ 2 ^ (r - 1))
    (hqbb : 1 ≤ q0 * bb) (hq00 : 0 ≤ q0) (hq01 : q0 ≤ 1 / 4)
    (hq0d : q0 = (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ r * (min β₀ 1 / 8) / 8)
    (hR0 : 4 / min β₀ 1 ≤ (R0 : ℝ)) (hR01 : 1 ≤ R0)
    (hC1 : 1 ≤ C1) (hC2 : C1 < 2) (hDl : Dl = r * (1 + 4 * (k * Δ₁)))
    (hdec : RandDecidesBy PL pL qL encList ListInstance.n
      (fun J => MaxListLE k J ∧ IsBoundedGraph (1 / (R0 : ℝ)) (Dl : ℝ) J.G) ListColorable
      (fun J => C1 ^ J.n) (expErr 1) zeroErr)
    (hD0 : 4 * (r + 1) / min β₀ 1 ≤ (D0 : ℝ)) (hD0r : r + 1 ≤ D0)
    (hL1 : (r : ℝ) / (2 * q0) ≤ (L1 : ℝ)) (hL1r : r ≤ L1)
    (hA : (2 : ℝ) ^ (r - 1) * CS ^ (D0 * L1) ≤ 2 ^ (D0 * L1 - 1))
    (hB : (2 : ℝ) ^ r * (k : ℝ) ^ (r + 1) * C1 ^ D0 ≤ ((C1 + 2) / 2) ^ D0)
    (hσ : (1 : ℝ) / (D0 * L1 : ℕ) ≤ (2 - C1) / 2)
    (hCS1 : 1 ≤ CS) (hCS : CS < 2) (hcS : 0 < cS)
    (hn0 : n0 = D0 * L1 + ⌈1 / cS⌉₊ + 1)
    (hseed : AllRunsBounded PS qS (encList I) (budget pS (encList I) (CS ^ I.n)) ∧
          ∀ w : Fin I.n → ℕ, IsListColoring I w → (badCount k Δ₁ I w : ℝ) ≤ β₀ * I.n →
            1 - expErr cS I.n ≤ coinFrac PS (encList I) (budget pS (encList I) (CS ^ I.n)) (IsColoringOutput I))
    (hTB : RandDecidesBy PT pT qT encListQ (fun J => J.I.n) (fun _ => True) (fun J => ListColorable J.I) TTf
      (expErr 1) zeroErr)
    (hQS : qS.eval 1 ≤ Q1) (hQL : qL.eval 1 ≤ Q1) (hQT : qT.eval 1 ≤ Q1)
    (hDS : qS.natDegree ≤ Dg) (hDL : qL.natDegree ≤ Dg) (hDT : qT.natDegree ≤ Dg)
    (hd : d = 2 * Dg + 1) (hC' : C' = Q1 * 4 ^ Dg + 2) (hcp : cp = CPof PS + CPof PL + CPof PT)
    (hm0 : m0 = 3 * (PS.length + PL.length + PT.length) + d + Dl + k + r + n0 + 4296)
    (hc0 : c0 = cp + n0 + r + D0 + L1 + bb + R0 + Dl + k + 1000)
    (bs : ℕ) (hbs : bs = bitSize (encList I))
    (L : ℕ) (hL : L = (encList I).length)
    (n : ℕ) (hn : n = I.n)
    (m : ℕ) (hm : m = n / D0)
    (ℓ : ℕ) (hℓ : ℓ = m / L1)
    (M' : ℕ) (hM' : M' = m * (r + 1))
    (T : ℕ) (hT : T = D0 * L1)
    (E : ℕ) (hE : E = C' * (bs + 1) ^ d)
    (Qb : ℕ) (hQb : Qb = 2 * bs + (bs + 1) * (bs + 2))
    (S0 : ℕ) (hS0 : S0 = L + c0)
    (W : ℕ) (hWd : W = E + ((bs + 8) * 36028797018963968 + bs + (12 + (n + 3) + bb * (ℓ + 1) + 2 + k * M' + 2 * S0)))
    (STEP : ℕ) (hSTEP : STEP = STEPv I d C' cp)
    (A : ℕ) (hAd : A = k ^ M')
    (N : ℕ) (hN : N = (n + 1) * bb ^ (ℓ + 1))
    (TS : ℕ) (hTS : TS = STEP + A * STEP + STEP)
    (BS : ℕ) (hBS : BS = budget pS (encList I) (CS ^ I.n))
    (Bx : ℕ) (hBx : Bx = ⌈((pL.eval (2 * bitSize (encList I)) : ℕ) : ℝ) * C1 ^ I.n⌉₊)
    (Bt : ℕ) (hBt : Bt = ⌈((pT.eval (2 * bitSize (encList I) + (bitSize (encList I) + 1) * (bitSize (encList I) + 2)) : ℕ) : ℝ) * (2 * 2 ^ (I.n - r * ℓ))⌉₊)
    (Bs : ℕ) (hBs : Bs = if I.n < n0 then BSm I pT TTf else 0)
    (KT : ℕ) (hKT : KT = KTRIAL I k r m ℓ BS Bx Bt)
    (TT1 : ℕ) (hTT1 : TT1 = CTRIAL I k Dl R0 r m ℓ PS PL PT BS Bx Bt)
    (qq : ℝ) (hqq : qq = if ListColorable I then q0 ^ (ℓ + 1) else 0) :
    n0 ≤ n → ∀ j, j < N → ∀ cur, cur ≤ zN0 I + j * TS → ∀ σ0, TC I W m ℓ r STEP cur σ0 → σ0 44 = 0 → PSHT W (TRIAL k Dl R0 r PS PL PT) (· = σ0) (TPost I W m ℓ r STEP cur TS σ0) f44 (fun _ => qq) KT TT1 := by
  have hLb : L ≤ bs := by rw [hL, hbs]; exact length_le_bitSize _
  have hnL : n < L := by rw [hn, hL]; exact n_lt_zL I
  have hzL : zL I = L := by rw [hL]; rfl
  have hNE := NE_le_zL I
  have hDCn := DC_le_NE I
  have hD01 : 1 ≤ D0 := by omega
  have hL11 : 1 ≤ L1 := by omega
  have hℓm : ℓ ≤ m := by rw [hℓ]; exact Nat.div_le_self _ _
  have hmn : m ≤ n := by rw [hm]; exact Nat.div_le_self _ _
  have hmD : m * D0 ≤ n := by rw [hm]; exact Nat.div_mul_le_self _ _
  have hℓL : ℓ * L1 ≤ m := by rw [hℓ]; exact Nat.div_mul_le_self _ _
  have hℓn : I.n / D0 / L1 = ℓ := by rw [hℓ, hm, hn]
  have hmn' : I.n / D0 = m := by rw [hm, hn]
  have hM'n : M' ≤ n := by rw [hM']; exact le_trans (Nat.mul_le_mul_left _ hD0r) hmD
  have hT1 : 1 ≤ T := by rw [hT]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hrT : r ≤ T := by rw [hT]; exact le_trans hL1r (Nat.le_mul_of_pos_left _ (by omega))
  have hD0T : D0 ≤ T := by rw [hT]; exact Nat.le_mul_of_pos_right _ (by omega)
  have eS := E_ok qS Q1 Dg bs Qb hQS hDS (by rw [hQb])
  have eL := E_ok qL Q1 Dg bs Qb hQL hDL (by rw [hQb])
  have eT := E_ok qT Q1 Dg bs Qb hQT hDT (by rw [hQb])
  rw [← hC', ← hd, ← hE] at eS eL eT
  have hbQ : bs ≤ Qb := by rw [hQb]; omega
  have hqSb : qS.eval bs ≤ qS.eval Qb := peval_mono qS hbQ
  have hqL2 : qL.eval (2 * bs) ≤ qL.eval Qb := peval_mono qL (by rw [hQb]; omega)
  have hE2 : 2 ^ E = 2 * 2 ^ (E - 1) := by rw [← pow_succ']; congr 1; omega
  have hEL : L ≤ 2 ^ (E - 1) := le_trans (by omega) (Nat.lt_two_pow_self (n := E - 1)).le
  obtain ⟨Z, hZW, hZS, hZrn, hZR0, hZkA, hZN, hZU, hZST, hZTS⟩ := rooms E L cp S0 r k R0 bb n ℓ M' W bs hnL.le
    (le_trans hℓm hmn) hM'n (by omega) hbb1 (by omega) (by omega)
  have hSTEPe : STEP = 2 ^ E + L + cp + 1 := by rw [hSTEP, hE, hbs, hL]; rfl
  rw [← hSTEPe] at hZST hZTS
  rw [← hAd] at hZkA hZTS
  rw [← hN] at hZN hZTS
  have hNtr : NTr I D0 L1 bb = N := by rw [hN, ← hℓn, hn]; rfl
  rw [← hTS] at hZTS
  have hzN0 : zN0 I = 33 * L + 560 := by rw [zN0_eq, hzL]

  rw [← hBS] at hseed
  have hqℓ1 : q0 ^ (ℓ + 1) ≤ 1 := pow_le_one₀ hq00 (by linarith)
  have hqq0 : 0 ≤ qq := by rw [hqq]; split_ifs <;> positivity
  have hqq1 : qq ≤ 1 := by rw [hqq]; split_ifs <;> linarith
  have hβ : 0 < min β₀ 1 := lt_min hβ₀ one_pos
  have hq0p : 0 < q0 := by rw [hq0d]; positivity
  have hcpS : CPof PS ≤ cp := by omega
  have hcpL : CPof PL ≤ cp := by omega
  have hcpT : CPof PT ≤ cp := by omega
  have hmMp : m * (r + 1) = M' := hM'.symm
  have hAk : k ^ (m * (r + 1)) = A := by rw [hAd, hM']
  have hW64 : (bs + 8) * 36028797018963968 + bs + n + 3 ≤ W := by omega

  intro hn0' j hj cur hcur σ0 hTC h44
  have hjT : j * TS ≤ N * TS := Nat.mul_le_mul_right _ hj.le
  have hcd := hTC.hd
  have hn1 : 1 ≤ I.n := by omega
  have hm1 : 1 ≤ m := by
    rw [hm]; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hrm : r * ℓ ≤ m := le_trans (Nat.mul_le_mul_right _ hL1r) (by rw [mul_comm]; exact hℓL)
  have hEnv : StepEnv I W k Dl R0 r (m * (r + 1)) PL pL qL C1 Bx E STEP (cur + STEP) :=
    { hk := by omega
      hdec := hdec
      hML := hI
      hR0 := hR01
      hBx := fun Wl _ idx => by rw [hBx]; exact budgetL_le I Wl k idx pL C1 (by linarith)
      hqE := fun Wl _ idx => le_trans (peval_mono qL (bitSize_yI I Wl k idx)) (by rw [← hbs]; omega)
      hc0 := by omega
      hST := by omega
      hroom := by rw [hAk]; omega
      hpw := by rw [hAk]; omega
      hBW := by omega
      hrW := by omega
      hkW := by omega
      hDl := by omega
      hrD := by rw [hDl]; exact Nat.le_mul_of_pos_right _ (by omega)
      hR0W := by rw [← hn]; omega }
  have hFE : FE I W PT pT qT TTf (r * ℓ) Bt (E - 1) STEP (cur + STEP) :=
    { hTB := hTB
      hBt := fun A' R hA' hc hr => by
        rw [hBt]; exact budgetT_le I A' R pT (r * ℓ) (le_trans hc (supQ_ge I A' R hA'))
          (le_trans hr (supR_ge I A' R))
      hqE := fun A' R => le_trans (peval_mono qT (bitSize_JQ I A' R)) (by rw [← hbs, ← hQb]; omega)
      hd := by omega
      hST := by omega
      hroom := by omega
      hroom2 := by omega
      hBW := by omega
      hDW := by omega }
  have hAq := hAq_lem q0 cS ℓ I.n hq00 hq01 hcS (by omega)
  have hMn := hMn_lem m r D0 I.n R0 (min β₀ 1) hβ (by omega) hD0 hR0 hR01
  have hrl2 := hrl2_lem r ℓ L1 m q0 hq0p hL1 hℓL
  rw [hTS, ← hAk, hKT, hTT1, hqq]
  exact trial_q k Dl R0 r m ℓ PS PL PT qS pL qL pT qT C1 TTf BS Bx Bt E E (E - 1) STEP cur σ0 hTC h44 hn1
    hseed.1 (by rw [← hbs]; omega) (by omega) (by omega) (by omega) hEnv (by omega) hFE (by omega) hm1 hrm Δ₁ β₀
    cS hseed.2 q0 hq00 hq01 hAq hβ₀ hr1 hR01 hq0d hMn (by rw [hDl]) hrl2

end KColoringFaster.ListBootstrap.BS
end


