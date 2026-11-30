-- Prove2me | Definitions.hex_06.hex_53.Def_KCF_BSD_1
-- name    : KCF_BSD_1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T09:57:26.416108+00:00
-- url     : https://prove2.me/theorems/0653e2eb-bcaa-593a-8165-ad54982fec68
-- title:
--   List bootstrap (Theorem 5.1), continuation part 1
-- statement:
--   Continuation part 1 of 8 of the machine-checked proof of the list-to-list bootstrap (Theorem 5.1, Algorithm 2), following `KCF_BSB_1`–`KCF_BSB_4`. This part contains the set-up of the parameters in registers and the main probabilistic Hoare triple of the algorithm.
--
--   Together with the earlier parts, these files prove that, given a bounded-degree list-colouring solver running in $O^*(C^n)$ time with $C<2$, a two-block solver running in $O^*(2^{n-|A_Q|}+2^{n-|B_R|})$ time, and a seed solver running in $O^*(C_S^n)$ time with $C_S<2$, there is $\varepsilon>0$ such that $k$-list colouring is decided by a randomized RAM program in $O^*((2-\varepsilon)^n)$ time with one-sided error $e^{-n}$.
--
--   **Formalization Note** Programs are programs of the integer RAM `CongruencyTU`; this file bundles definitions with the supporting lemmas they need and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 5.2, proof of Theorem 5.1 (General bootstrap), pp. 22-24, and Algorithm 2

import Mathlib
import Definitions.hex_28.hex_4c.Def_KCF_L31_M
import Definitions.hex_81.hex_5f.Def_KCF_BSB_4

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

theorem setup_ht2 (I : ListInstance) (W : ℕ) (hW : WOK I W) (s45 : ℤ) :
    SHT W (.seq INIT0 COPY0) (fun σ => PreS (encList I) σ ∧ σ 45 = s45)
      (fun σ => (GB I σ ∧ σ 45 = s45) ∧ ∀ a, zArr I 1 ≤ a → σ a = 0) (CSETUP (zL I)) := by
  have hL := n_lt_zL I
  have h0 := zArr_ge I 0
  have hA0 : zArr I 0 = zB I + zL I + 400 := by rw [zArr_zero]; rfl
  have hA1 : zArr I 1 = zArr I 0 + zL I + 2 := by unfold zArr zS; ring
  have hlt := zArr_lt I 0 (by norm_num)
  unfold WOK at hW
  have hzB := zB_eq I
  have hiB : inBase (encList I).length = zB I := rfl
  have hlen : (encList I).length = zL I := rfl
  have s1 : SHT W (.asg 60 (.add (.v 18) (.c 400))) (fun σ => PreS (encList I) σ ∧ σ 45 = s45)
      (fun σ => (PreS (encList I) σ ∧ σ 45 = s45) ∧ σ 60 = zArr I 0) 4 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨⟨h16, h17, h18, hin, hz⟩, h45⟩
    change σ 18 = (zB I : ℤ) + (zL I : ℤ) at h18
    change σ 17 = (zB I : ℤ) at h17
    change σ 16 = (zL I : ℤ) at h16
    change ∀ j < zL I, σ (zB I + j) = (encList I).getD j 0 at hin
    change ∀ a, zB I + zL I ≤ a → σ a = 0 at hz
    simp only [Ex.ok, Ex.eval, h18]
    refine ⟨by norm_num, ⟨by norm_num, by simp; omega, by omega⟩, ⟨⟨?_, ?_, ?_, fun j hj => ?_, fun a ha => ?_⟩,
      by rw [Function.update_of_ne (by norm_num)]; exact h45⟩, ?_⟩
    · rw [Function.update_of_ne (by norm_num)]; exact h16
    · rw [Function.update_of_ne (by norm_num)]; exact h17
    · rw [Function.update_of_ne (by norm_num)]; exact h18
    · rw [Function.update_of_ne (by omega)]; exact hin j hj
    · rw [Function.update_of_ne (by omega)]; exact hz a ha
    · rw [Function.update_self, hA0]; push_cast; ring
  have s2 := abs_ht I W hW s45 15 le_rfl
  have hc : SHT W COPY0 (fun σ => (PreS (encList I) σ ∧ σ 45 = s45) ∧ ∀ t', t' ≤ 15 → σ (60 + t') = zArr I t')
      (fun σ => (GB I σ ∧ σ 45 = s45) ∧ ∀ a, zArr I 1 ≤ a → σ a = 0) (forCost (zL I) 1 (5 + (1 + 4))) := by
    apply SHT.of_forall''
    rintro σ0 ⟨⟨⟨h16, h17, h18, hin, hz⟩, h45⟩, ha⟩
    change σ0 16 = (zL I : ℤ) at h16
    change σ0 17 = (zB I : ℤ) at h17
    change ∀ j < zL I, σ0 (zB I + j) = (encList I).getD j 0 at hin
    change ∀ a, zB I + zL I ≤ a → σ0 a = 0 at hz
    have h60 := ha 0 (by norm_num)
    simp only [Nat.add_zero] at h60
    have hm := map_ht (W := W) 21 22 (.v 16) (.v 60) (.asg 22 (.rd (.add (.v 17) (.v 21))))
      (fun a => a = 21 ∨ a = 22) σ0 (zL I) (zArr I 0) (fun j => (encList I).getD j 0) 5
      (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (fun a ha => by omega)
      (by simp [Ex.depth]) (by simp [Ex.depth])
      (fun σ hf => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hf 16 (by omega), h16],
        by simp [Ex.ok], by simp only [Ex.eval]; rw [hf 60 (by omega), h60]⟩)
      (by omega) (by omega) (by omega)
      (fun j hj σ hf hσ => by
        apply SHT.asg (by simp [Ex.depth])
        intro σ' hσ'
        rw [hσ']
        have e17 : σ 17 = zB I := by rw [hf 17 (by omega), h17]
        have ev : (Ex.eval σ ((Ex.v 17).add (Ex.v 21))).toNat = zB I + j := by
          simp only [Ex.eval, e17, hσ]; omega
        refine ⟨by norm_num, ⟨⟨by simp [Ex.ok], by simp [Ex.ok], ?_⟩, ?_⟩, ?_, ?_⟩
        · simp only [Ex.eval, e17, hσ]; omega
        · rw [ev] at *; simp only [Ex.eval, e17, hσ]; push_cast; omega
        · intro a ha
          rw [Function.update_of_ne (fun e => ha ⟨Or.inr e, by omega⟩)]
        · simp only [Function.update_self, Ex.eval, e17, hσ]
          rw [show ((zB I : ℤ) + j).toNat = zB I + j by omega, hf _ (by omega), hin j hj])
    refine hm.mono (fun _ h => h) ?_ le_rfl
    rintro σ ⟨hf, hv⟩
    refine ⟨⟨⟨by rw [hf 16 (by omega), h16], fun t ht => ?_, fun j hj => hv j hj⟩, by rw [hf 45 (by omega), h45]⟩,
      fun a ha' => by rw [hf a (by omega)]; exact hz a (by omega)⟩
    rw [hf (60 + t) (by omega), ha t (by omega)]
  refine (SHT.seq (SHT.seq s1 s2) hc).mono (fun _ h => h) (fun _ h => h) ?_
  unfold CSETUP; simp [Ex.size]

noncomputable def STEPv (I : ListInstance) (d C CP : ℕ) : ℕ :=
  2 ^ (C * (bitSize (encList I) + 1) ^ d) + (encList I).length + CP + 1

def SETA (d C CP : ℕ) : St := .seq (L31.SETUP d C CP) (.seq (.asg 45 (.v 42)) (.seq INIT0 COPY0))

noncomputable def CSETA (I : ListInstance) (d C : ℕ) : ℕ :=
  L31.CSETUP (encList I).length (bitSize (encList I)) d (C * (bitSize (encList I) + 1) ^ d) + (2 + CSETUP (zL I))

theorem setA_ht (I : ListInstance) (W d C CP : ℕ) (hC : 1 ≤ C)
    (hWs : C * (bitSize (encList I) + 1) ^ d + bitSize (encList I) + CP + 10 ≤ W) (hW : WOK I W)
    (hSW : STEPv I d C CP < 2 ^ W) :
    SHT W (SETA d C CP) (PreS (encList I))
      (fun σ => (GB I σ ∧ σ 45 = STEPv I d C CP) ∧ ∀ a, zArr I 1 ≤ a → σ a = 0) (CSETA I d C) := by
  have hx : 1 ≤ (encList I).length := by have := nn_le_zL I; unfold zL at this; omega
  apply SHT.of_forall''
  intro σ0 hP
  have a1 := L31.setup_ht (W := W) d C CP hP hx hC hWs
  have a2 : SHT W (.asg 45 (.v 42)) (fun σ => (∀ j, j ≠ 42 → (j < 70 ∨ 76 < j) → σ j = σ0 j) ∧
        σ 42 = ((2 ^ (C * (bitSize (encList I) + 1) ^ d) + (encList I).length + CP + 1 : ℕ) : ℤ))
      (fun σ => PreS (encList I) σ ∧ σ 45 = STEPv I d C CP) 2 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨hf, h42⟩
    obtain ⟨h16, h17, h18, hin, hz⟩ := hP
    have hib : 80 ≤ inBase (encList I).length := by unfold inBase; omega
    refine ⟨by norm_num, by simp [Ex.ok], ⟨?_, ?_, ?_, fun j hj => ?_, fun a ha => ?_⟩, ?_⟩
    · rw [Function.update_of_ne (by norm_num), hf 16 (by norm_num) (by norm_num), h16]
    · rw [Function.update_of_ne (by norm_num), hf 17 (by norm_num) (by norm_num), h17]
    · rw [Function.update_of_ne (by norm_num), hf 18 (by norm_num) (by norm_num), h18]
    · rw [Function.update_of_ne (by omega), hf _ (by omega) (by omega), hin j hj]
    · rw [Function.update_of_ne (by omega), hf _ (by omega) (by omega), hz a ha]
    · rw [Function.update_self]; simp only [Ex.eval, h42]; rfl
  have a3 := setup_ht2 I W hW (STEPv I d C CP)
  exact (SHT.seq a1 (SHT.seq a2 a3)).mono (fun _ h => h) (fun _ h => h) (by unfold CSETA; simp [Ex.size])

def SETB : St := .seq PARSE (.seq RENAME ENP)

noncomputable def CSETB (I : ListInstance) : ℕ := CPARSE I.n (zL I) + (CREN (NE I) + CENP I.n)

def Z6 (I : ListInstance) (σ : ℕ → ℤ) : Prop := ∀ a, zArr I 6 ≤ a → ¬ Slot I 15 a → σ a = 0

theorem setB_ht (I : ListInstance) (W : ℕ) (hW : WOK I W) (S : ℤ) :
    SHT W SETB (fun σ => (GB I σ ∧ σ 45 = S) ∧ ∀ a, zArr I 1 ≤ a → σ a = 0)
      (fun σ => Base I σ ∧ AH I σ 15 I.n (fun u => (eN I u : ℤ)) ∧ σ 45 = S ∧ Z6 I σ) (CSETB I) := by
  have hzs : zS I = zL I + 2 := rfl
  have hA : 400 ≤ zA I := by unfold zA; omega
  apply SHT.of_forall''
  rintro σ0 ⟨⟨hG, h45⟩, hz⟩
  refine SHT.seq (parse_ht I σ0 W hW hG) (SHT.of_forall'' ?_)
  rintro σ1 ⟨hf1, h40, h41, hEV, hEO, hSZ⟩
  have hR : RP I σ1 := ⟨hG.fr I hf1 (fun a ha => by unfold XP Slot at ha; unfold GBa; simp only [zArr] at ha ⊢; omega),
    h40, h41, hEV, hEO, hSZ⟩
  refine SHT.seq (rename_ht I W hW σ1 hR) (SHT.of_forall'' ?_)
  rintro σ2 ⟨hf2, hB2⟩
  have z2 : ∀ a, zArr I 6 ≤ a → σ2 a = 0 := fun a ha => by
    rw [hf2 a (by unfold XREN Slot; simp only [zArr] at ha ⊢; omega),
      hf1 a (by unfold XP Slot; simp only [zArr] at ha ⊢; omega), hz a (by simp only [zArr] at ha ⊢; omega)]
  have hCP : CP I (fun _ => False) W σ2 := ⟨hB2, hW, fun j hj => by
    rw [z2 _ (by simp only [zArr]; omega)]; simp⟩
  refine (enp_ht hCP).mono (fun _ h => h) (fun σ ⟨hf3, hEN⟩ => ⟨hB2.fr I hf3 (fun a ha hb => by
      unfold BaseA GBa Slot at hb; unfold XE Slot at ha; simp only [zArr] at ha hb; omega), hEN, ?_, fun a ha hs => ?_⟩) le_rfl
  · rw [hf3 45 (by unfold XE Slot; simp only [zArr]; omega), hf2 45 (by unfold XREN Slot; simp only [zArr]; omega),
      hf1 45 (by unfold XP Slot; simp only [zArr]; omega), h45]
  · rw [hf3 a (by unfold XE; intro h; rcases h with h | h
                  · simp only [zArr] at ha; omega
                  · exact hs h), z2 a ha]

theorem u_ne' {σ : ℕ → ℤ} {a b : ℕ} {z : ℤ} (h : b ≠ a) : Function.update σ a z b = σ b :=
  Function.update_of_ne h _ _

def CST1 (D0 L1 r : ℕ) : St := .seq (.asg 48 (.div (.v 40) (.c D0))) (.seq (.asg 49 (.div (.v 48) (.c L1)))
  (.seq (.asg 55 (.c r)) (.seq (.asg 57 (.c (r + 1))) (.seq (.asg 54 (.mul (.c r) (.v 49)))
  (.seq (.asg 43 (.add (.mul (.c 33) (.v 16)) (.c 560))) (.seq (.asg 44 (.c 0)) (.asg 56 (.add (.v 40) (.c 1)))))))))

def CSX (a : ℕ) : Prop := a = 48 ∨ a = 49 ∨ a = 55 ∨ a = 57 ∨ a = 54 ∨ a = 43 ∨ a = 44 ∨ a = 56

theorem zN0_eq (I : ListInstance) : zN0 I = 33 * zL I + 560 := by
  unfold zN0 zA zB zS inBase zL; ring

theorem cst1_gen (W D0 L1 r n L m l : ℕ) (σ0 : ℕ → ℤ)
    (h40 : σ0 40 = n) (h16 : σ0 16 = L) (e1 : (n : ℤ) / (D0 : ℤ) = (m : ℤ)) (e2 : (m : ℤ) / (L1 : ℤ) = (l : ℤ))
    (hm : m ≤ n) (hl : l ≤ n) (hrl : r * l ≤ r * n) (hLW : 33 * L + 560 < 2 ^ W)
    (hW : r * n + r + n + D0 + L1 + 2 < 2 ^ W) :
    SHT W (CST1 D0 L1 r) (· = σ0)
      (fun σ => Fr CSX σ0 σ ∧ σ 48 = m ∧ σ 49 = l ∧ σ 55 = r ∧ σ 57 = r + 1 ∧
        σ 54 = (r * l : ℕ) ∧ σ 43 = (33 * L + 560 : ℕ) ∧ σ 44 = 0 ∧ σ 56 = n + 1) 30 := by
  obtain ⟨P, hP⟩ : ∃ P, P = r * n := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = r * l := ⟨_, rfl⟩
  have e3 : (r : ℤ) * (l : ℤ) = (Q : ℤ) := by rw [hQ]; push_cast; ring
  rw [← hP, ← hQ] at hrl; rw [← hP] at hW; rw [← hQ]
  have e4 : (33 : ℤ) * (L : ℤ) + 560 = ((33 * L + 560 : ℕ) : ℤ) := by push_cast; ring
  have e5 : (33 : ℤ) * (L : ℤ) = ((33 * L : ℕ) : ℤ) := by push_cast; ring
  have e6 : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  apply SHT.of_wp (by simp [CST1, St.dok, Ex.depth]) _ (by simp [CST1, St.cost, Ex.size])
  intro σ e; subst e
  simp (disch := omega) only [CST1, wp, Ex.ok, Ex.eval, u_ne', Function.update_self, h40, h16, e1, e2, e3, e4, e5, e6]
  refine ⟨by norm_num, ⟨by norm_num, ?_, ?_⟩, by norm_num, ⟨by norm_num, ?_, ?_⟩, by norm_num, ?_, by norm_num, ?_,
    by norm_num, ⟨?_, by norm_num, ?_⟩, by norm_num, ⟨⟨?_, by norm_num, ?_⟩, ?_, ?_⟩, by norm_num, ?_, by norm_num,
    ⟨by norm_num, ?_, ?_⟩, ?_⟩
  all_goals try omega
  all_goals try (simp; omega)
  refine ⟨fun a ha => ?_, trivial, trivial, trivial, trivial, trivial, by push_cast; ring, trivial, trivial⟩
  unfold CSX at ha
  simp only [not_or] at ha
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := ha
  simp only [u_ne' a1, u_ne' a2, u_ne' a3, u_ne' a4, u_ne' a5, u_ne' a6, u_ne' a7, u_ne' a8]

def NLOOP (b : ℕ) : St := St.forL 58 (.add (.v 49) (.c 1)) (.asg 56 (.mul (.v 56) (.c b)))

theorem nloop_ht (W b l n : ℕ) (σ0 : ℕ → ℤ) (h49 : σ0 49 = l) (h56 : σ0 56 = n + 1) (hb : 1 ≤ b)
    (hN : (n + 1) * b ^ (l + 1) + l + b + 4 < 2 ^ W) :
    SHT W (NLOOP b) (· = σ0) (fun σ => Fr (fun a => a = 56 ∨ a = 58) σ0 σ ∧ σ 56 = ((n + 1) * b ^ (l + 1) : ℕ))
      (forCost (l + 1) 3 4) := by
  have hpow : ∀ j, j ≤ l + 1 → (n + 1) * b ^ j ≤ (n + 1) * b ^ (l + 1) := fun j hj =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb hj)
  have c1 : ∀ σ : ℕ → ℤ, Ex.ok W σ (Ex.c 1) := fun σ => by
    show (1 : ℤ).natAbs < 2 ^ W; rw [show (1 : ℤ).natAbs = 1 from rfl]; omega
  have cb : ∀ σ : ℕ → ℤ, Ex.ok W σ (Ex.c b) := fun σ => by
    show (b : ℤ).natAbs < 2 ^ W; rw [Int.natAbs_natCast]; omega
  have h := SHT.forL (W := W) (i := 58) (hi := .add (.v 49) (.c 1)) (body := .asg 56 (.mul (.v 56) (.c b)))
    (P := (· = σ0)) (l + 1) (fun j σ => Fr (fun a => a = 56 ∨ a = 58) σ0 σ ∧ σ 56 = ((n + 1) * b ^ j : ℕ)) (Tb := 4)
    (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ e => by
      subst e
      refine ⟨fun a ha => by rw [u_ne' (fun e => ha (Or.inr e))], ?_⟩
      rw [u_ne' (by norm_num), h56]; push_cast; ring)
    (fun j σ hj ⟨hf, _⟩ => by
      have e49 : σ 49 = l := by rw [hf 49 (by omega), h49]
      refine ⟨⟨by simp [Ex.ok], c1 σ, ?_⟩, ?_⟩
      · simp only [Ex.eval, e49]; rw [show (l : ℤ) + 1 = ((l + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
        omega
      · simp only [Ex.eval, e49]; push_cast; ring)
    (fun j σ z ⟨hf, h⟩ => ⟨fun a ha => by rw [u_ne' (fun e => ha (Or.inr e))]; exact hf a ha,
      by rw [u_ne' (by norm_num)]; exact h⟩)
    (fun j hj => by
      apply SHT.asg (by simp [Ex.depth])
      rintro σ ⟨⟨hf, h⟩, h58⟩
      have hj1 := hpow (j + 1) (by omega)
      refine ⟨by norm_num, ⟨by simp [Ex.ok], cb σ, ?_⟩, ⟨fun a ha => ?_, ?_⟩, ?_⟩
      · simp only [Ex.eval, h]
        rw [show (((n + 1) * b ^ j : ℕ) : ℤ) * (b : ℤ) = (((n + 1) * b ^ (j + 1) : ℕ) : ℤ) by push_cast; ring,
          Int.natAbs_natCast]; omega
      · rw [u_ne' (fun e => ha (Or.inl e))]; exact hf a ha
      · rw [Function.update_self]; simp only [Ex.eval, h]; push_cast; ring
      · rw [u_ne' (by norm_num)]; exact h58)
  exact h.mono (fun _ h => h) (fun σ ⟨h1, _⟩ => h1) (by simp [Ex.size])

def SETALL (d C CP D0 L1 r b : ℕ) : St := .seq (SETA d C CP) (.seq SETB (.seq (CST1 D0 L1 r) (NLOOP b)))

noncomputable def CSETALL (I : ListInstance) (d C D0 L1 : ℕ) : ℕ :=
  CSETA I d C + (CSETB I + (30 + forCost (I.n / D0 / L1 + 1) 3 4))

def SPost (I : ListInstance) (W STEP D0 L1 r b : ℕ) (σ : ℕ → ℤ) : Prop :=
  TC I W (I.n / D0) (I.n / D0 / L1) r STEP (zN0 I) σ ∧
    σ 56 = ((I.n + 1) * b ^ (I.n / D0 / L1 + 1) : ℕ) ∧ σ 44 = 0 ∧ Z6 I σ

theorem setall_ht (I : ListInstance) (W d C CP D0 L1 r b : ℕ) (hC : 1 ≤ C)
    (hWs : C * (bitSize (encList I) + 1) ^ d + bitSize (encList I) + CP + 10 ≤ W) (hWk : WOK I W)
    (hSW : STEPv I d C CP < 2 ^ W) (hD0 : 1 ≤ D0) (hL1 : 1 ≤ L1)
    (hW : r * I.n + r + I.n + D0 + L1 + 2 < 2 ^ W) (hb : 1 ≤ b)
    (hN : (I.n + 1) * b ^ (I.n / D0 / L1 + 1) + I.n / D0 / L1 + b + 4 < 2 ^ W) :
    SHT W (SETALL d C CP D0 L1 r b) (PreS (encList I)) (SPost I W (STEPv I d C CP) D0 L1 r b)
      (CSETALL I d C D0 L1) := by
  have hzs : zS I = zL I + 2 := rfl
  have hA : 400 ≤ zA I := by unfold zA; omega
  have hz := zN0_eq I
  refine SHT.seq (setA_ht I W d C CP hC hWs hWk hSW) (SHT.seq (setB_ht I W hWk _) (SHT.of_forall'' ?_))
  rintro σ0 ⟨hB, hEN, h45, hZ⟩
  have h40 : σ0 40 = I.n := hB.hR.h40
  have h16 : σ0 16 = zL I := hB.hR.hG.h16
  have hm : I.n / D0 ≤ I.n := Nat.div_le_self _ _
  have hl : I.n / D0 / L1 ≤ I.n := (Nat.div_le_self _ _).trans hm
  have hWk' := hWk; unfold WOK at hWk'
  refine SHT.seq (cst1_gen W D0 L1 r I.n (zL I) (I.n / D0) (I.n / D0 / L1) σ0 h40 h16 (by norm_cast) (by norm_cast)
    hm hl (Nat.mul_le_mul_left _ hl) (by omega) hW) (SHT.of_forall'' ?_)
  rintro σ1 ⟨hf1, h48, h49, h55, h57, h54, h43, h44, h56⟩
  refine (nloop_ht W b (I.n / D0 / L1) I.n σ1 h49 (by rw [h56]) hb hN).mono (fun _ h => h)
    (fun σ ⟨hf2, h56'⟩ => ?_) le_rfl
  have hf : Fr (fun a => CSX a ∨ a = 56 ∨ a = 58) σ0 σ := fun a ha => by
    rw [hf2 a (fun h => ha (Or.inr h)), hf1 a (fun h => ha (Or.inl h))]
  have hX : ∀ a, (CSX a ∨ a = 56 ∨ a = 58) → 43 ≤ a ∧ a ≤ 58 := fun a ha => by unfold CSX at ha; omega
  have e : ∀ a, (a = 43 ∨ a = 44 ∨ a = 48 ∨ a = 49 ∨ a = 54 ∨ a = 55 ∨ a = 57) → σ a = σ1 a := fun a ha =>
    hf2 a (by omega)
  refine ⟨⟨hB.fr I hf (fun a ha hb' => by
      have := hX a ha; unfold BaseA GBa Slot at hb'; simp only [zArr] at hb'; omega), hWk,
    hEN.fr I hf (fun a ha => by have := hX a ha; have := zArr_ge I 15; omega),
    by rw [hf 45 (by unfold CSX; omega), h45], by rw [e 48 (by omega), h48], by rw [e 49 (by omega), h49],
    by rw [e 54 (by omega), h54], by rw [e 55 (by omega), h55], by rw [e 57 (by omega), h57],
    by rw [e 43 (by omega), h43, hz], le_rfl, fun a ha => ?_⟩, h56', by rw [e 44 (by omega), h44], fun a ha hs => ?_⟩
  · have : zArr I 15 + zS I ≤ zN0 I := zArr_lt I 15 (by norm_num)
    rw [hf a (fun h => by have := hX a h; omega)]
    exact hZ a (by simp only [zArr] at this ⊢; omega) (fun h => by unfold Slot at h; omega)
  · rw [hf a (fun h => by have := hX a h; have := zArr_ge I 6; omega)]; exact hZ a ha hs

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

def MAIN (d C CP D0 L1 r b n0 k Dl R0 : ℕ) (PSd PL PT : Program) : PS :=
  .seq (.st (SETALL d C CP D0 L1 r b))
    (.seq (.ite (.c n0) (.v 40) (LOOP (TRIAL k Dl R0 r PSd PL PT)) (CALLTB PT)) (.st OUTP))

noncomputable def mOfD (I : ListInstance) (D0 : ℕ) : ℕ := I.n / D0
noncomputable def lOfD (I : ListInstance) (D0 L1 : ℕ) : ℕ := I.n / D0 / L1
noncomputable def NTr (I : ListInstance) (D0 L1 b : ℕ) : ℕ := (I.n + 1) * b ^ (I.n / D0 / L1 + 1)

noncomputable def BSm (I : ListInstance) (p : Polynomial ℕ) (TT : ListQInstance → ℝ) : ℕ :=
  budget p (encListQ (JQ I ∅ (fun _ => False))) (TT (JQ I ∅ (fun _ => False)))

noncomputable def CMAIN (I : ListInstance) (d C D0 L1 n0 : ℕ) (PT : Program) (Bsm TT1 : ℕ) : ℕ :=
  CSETALL I d C D0 L1 + ((Ex.c n0).size + (Ex.v 40).size + (TT1 + (CTBS I + CCALL PT Bsm) + 2) + OUTP.cost)

theorem gLp_zero (q : ℝ) (N : ℕ) (σ : ℕ → ℤ) (h : σ 44 = 0) : gLp q N 0 σ = 1 - (1 - q) ^ N := by
  simp [gLp, h]

theorem main_ht (I : ListInstance) (W d C cp D0 L1 r b n0 k Dl R0 : ℕ) (PSd PL PT : Program)
    (pT qT : Polynomial ℕ) (TTf : ListQInstance → ℝ) (hC : 1 ≤ C)
    (hWs : C * (bitSize (encList I) + 1) ^ d + bitSize (encList I) + cp + 10 ≤ W) (hWk : WOK I W)
    (hSW : STEPv I d C cp < 2 ^ W) (hD0 : 1 ≤ D0) (hL1 : 1 ≤ L1)
    (hW : r * I.n + r + I.n + D0 + L1 + 2 < 2 ^ W) (hb : 1 ≤ b)
    (hN : NTr I D0 L1 b + I.n / D0 / L1 + b + 4 < 2 ^ W) (hn0W : n0 < 2 ^ W) (h64 : 64 < 2 ^ W)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (KT TT1 TS : ℕ)
    (hTR : n0 ≤ I.n → ∀ j, j < NTr I D0 L1 b → ∀ cur, cur ≤ zN0 I + j * TS → ∀ σ0,
      TC I W (I.n / D0) (I.n / D0 / L1) r (STEPv I d C cp) cur σ0 → σ0 44 = 0 →
      PSHT W (TRIAL k Dl R0 r PSd PL PT) (· = σ0)
        (TPost I W (I.n / D0) (I.n / D0 / L1) r (STEPv I d C cp) cur TS σ0) f44 (fun _ => q) KT TT1)
    (hTB : RandDecidesBy PT pT qT encListQ (fun J => J.I.n) (fun _ => True) (fun J => ListColorable J.I) TTf
      (expErr 1) zeroErr)
    (Es : ℕ) (hqE : I.n < n0 → qT.eval (bitSize (encListQ (JQ I ∅ (fun _ => False)))) ≤ Es)
    (hSTs : I.n < n0 → 2 ^ Es + 2 * zL I + CPof PT + 1 ≤ STEPv I d C cp)
    (hrooms : I.n < n0 → 4 * (2 ^ Es + zN0 I + CPof PT) + 4 < 2 ^ W)
    (hrooms2 : I.n < n0 → zN0 I + STEPv I d C cp + 3 * zL I + 100 < 2 ^ W)
    (Bs : ℕ) (hBs : I.n < n0 → BSm I pT TTf ≤ Bs) :
    PSHT W (MAIN d C cp D0 L1 r b n0 k Dl R0 PSd PL PT) (PreS (encList I)) (QM I W) (goodPot W (· = [1]))
      (fun _ => if n0 ≤ I.n then 1 - (1 - q) ^ NTr I D0 L1 b else
        if ListColorable I then 1 - expErr 1 I.n else 0)
      (0 + ((NTr I D0 L1 b * KT + (0 + Bs)) + 0))
      (CMAIN I d C D0 L1 n0 PT Bs
        (forCost (NTr I D0 L1 b) (Ex.v 56).size ((Ex.v 44).size + (Ex.c 0).size + (TT1 + 0 + 2)))) := by
  have hNW : NTr I D0 L1 b + 2 < 2 ^ W := by
    have h := hN; generalize I.n / D0 / L1 = x at h; omega
  set V : ℝ := if n0 ≤ I.n then 1 - (1 - q) ^ NTr I D0 L1 b else
    if ListColorable I then 1 - expErr 1 I.n else 0 with hV
  set N := NTr I D0 L1 b with hNd
  set STEP := STEPv I d C cp
  have hzs : zS I = zL I + 2 := rfl
  have hA : 400 ≤ zA I := by unfold zA; omega
  have s1 : PSHT W (.st (SETALL d C cp D0 L1 r b)) (PreS (encList I)) (SPost I W STEP D0 L1 r b)
      (fun _ => V) (fun _ => V) 0 (CSETALL I d C D0 L1) := by
    apply PSHT.st _ (Inv16.const _) (Inv16.const _)
    intro σ0 hP
    exact (setall_ht I W d C cp D0 L1 r b hC hWs hWk hSW hD0 hL1 hW hb hN).mono (fun σ e => e ▸ hP)
      (fun σ h => ⟨h, le_rfl⟩) le_rfl
  refine PSHT.seq s1 (PSHT.seq (h := f44) ?_ ((outp_ht I W h64).mono (fun _ h => h) (fun _ h => h)
    (goodPot_inv16 W _) (goodPot_inv16 W _) f44_inv f44_inv (fun _ _ => le_rfl) (fun _ _ => le_rfl) le_rfl le_rfl))
  refine PSHT.ite (T1 := forCost N (Ex.v 56).size ((Ex.v 44).size + (Ex.c 0).size + (TT1 + 0 + 2)))
    (T2 := CTBS I + CCALL PT Bs) (Inv16.const _) (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun σ _ => ⟨by show (n0 : ℤ).natAbs < 2 ^ W; rw [Int.natAbs_natCast]; exact hn0W, by simp [Ex.ok]⟩) ?_ ?_
  · apply PSHT.of_forall3
    rintro σS ⟨⟨hT, h56, h44, hZ⟩, hle⟩
    have h40 : σS 40 = I.n := hT.hB.hR.h40
    simp only [Ex.eval, h40] at hle
    have hn0 : n0 ≤ I.n := by exact_mod_cast hle
    have hl := loop_ht (I := I) (W := W) (TRIAL k Dl R0 r PSd PL PT) (I.n / D0) (I.n / D0 / L1) r STEP (zN0 I) TS N q
      hq0 hq1 KT TT1 hNW (hTR hn0) σS hT h56 (Or.inl h44)
    refine hl.mono (fun _ h => h) (fun σ ⟨⟨_, _, hfo⟩, _⟩ => hfo) (gLp_inv q N N) f44_inv (gLp_inv q N 0)
      (Inv16.const _) (fun σ _ => by simp [gLp, f44]) (fun σ e => ?_) (by omega) le_rfl
    rw [e, gLp_zero q N σS h44, hV, if_pos hn0]
  · apply PSHT.of_forall3
    rintro σS ⟨⟨hT, h56, h44, hZ⟩, hle⟩
    have h40 : σS 40 = I.n := hT.hB.hR.h40
    simp only [Ex.eval, h40] at hle
    have hn0 : I.n < n0 := by
      by_contra hc; exact hle (by exact_mod_cast (show n0 ≤ I.n by omega))
    have g7 := zArr_ge I 7
    have hnL := n_lt_zL I
    have hCP : CP I (fun _ => False) W σS := ⟨hT.hB, hT.hW, fun j hj => by
      rw [hZ _ (by simp only [zArr] at g7 ⊢; omega) (by unfold Slot; simp only [zArr]; omega)]; simp⟩
    have hPC : PC I (fun _ => False) W (fun _ => False) σS := ⟨hCP, fun c hc => by
      have := DC_le_NE I; have := NE_le_zL I
      rw [hZ _ (by simp only [zArr]; omega) (by unfold Slot; simp only [zArr]; omega)]; simp⟩
    have hAF : AFS I ∅ σS := fun u hu => by
      have := n_lt_zL I
      rw [hZ _ (by simp only [zArr]; omega) (by unfold Slot; simp only [zArr]; omega)]; simp
    have hEF : ∀ v, v < I.n → σS (zArr I 10 + v) = 0 := fun v hv => by
      have := n_lt_zL I
      exact hZ _ (by simp only [zArr]; omega) (by unfold Slot; simp only [zArr]; omega)
    have hs := small_ht PT pT qT TTf hTB Es STEP (zN0 I) σS hPC hAF hEF hT.h43 hT.h45 le_rfl hT.hfresh h44
      (hqE hn0) (hSTs hn0) (hrooms hn0) (hrooms2 hn0)
    refine hs.mono (fun _ h => h) (fun _ h => h) f44_inv f44_inv (Inv16.const _) (Inv16.const _)
      (fun _ _ => le_rfl) (fun σ _ => ?_) (by have := hBs hn0; unfold BSm at this; omega)
      (by have := CCALL_mono PT (hBs hn0); unfold BSm at this; omega)
    rw [hV, if_neg (by omega)]

end KColoringFaster.ListBootstrap.BS
end


