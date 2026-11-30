-- Prove2me | Definitions.hex_81.hex_ea.Def_KCF_BSD_3
-- name    : KCF_BSD_3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:53:46.801787+00:00
-- url     : https://prove2.me/theorems/81ea8cb1-8c32-47c9-ab7b-479f2ac66d4a
-- title:
--   List bootstrap (Theorem 5.1), continuation part 3
-- statement:
--   Continuation part 3 of 8 of the machine-checked proof of the list-to-list bootstrap (Theorem 5.1, Algorithm 2), following `KCF_BSB_1`–`KCF_BSB_4`. This part contains bit-size bounds for the subroutine inputs and polynomial bounds on the costs of the RAM routines.
--
--   Together with the earlier parts, these files prove that, given a bounded-degree list-colouring solver running in $O^*(C^n)$ time with $C<2$, a two-block solver running in $O^*(2^{n-|A_Q|}+2^{n-|B_R|})$ time, and a seed solver running in $O^*(C_S^n)$ time with $C_S<2$, there is $\varepsilon>0$ such that $k$-list colouring is decided by a randomized RAM program in $O^*((2-\varepsilon)^n)$ time with one-sided error $e^{-n}$.
--
--   **Formalization Note** Programs are programs of the integer RAM `CongruencyTU`; this file bundles definitions with the supporting lemmas they need and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 5.2, proof of Theorem 5.1 (General bootstrap), pp. 22-24, and Algorithm 2

import Mathlib
import Definitions.hex_50.hex_a8.Def_KCF_BSD_2

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

theorem bitSize_cons' (a : ℤ) (l : List ℤ) : bitSize (a :: l) = 1 + Nat.size a.natAbs + bitSize l := by
  simp [bitSize]

theorem bitSize_le_two (l : List ℤ) (h : ∀ z ∈ l, z = 0 ∨ z = 1) : bitSize l ≤ 2 * l.length := by
  induction l with
  | nil => simp [bitSize]
  | cons a l ih =>
    rw [bitSize_cons', List.length_cons]
    have ha := h a (by simp)
    have := ih (fun z hz => h z (by simp [hz]))
    rcases ha with rfl | rfl <;> simp <;> omega

theorem adjBits_01 {n : ℕ} (G : SimpleGraph (Fin n)) : ∀ z ∈ adjBits G, z = 0 ∨ z = 1 := by
  intro z hz
  unfold adjBits at hz
  simp only [List.mem_flatMap, List.mem_map] at hz
  obtain ⟨i, _, j, _, rfl⟩ := hz
  split_ifs <;> simp

theorem bitSize_adj_le {n : ℕ} (G G' : SimpleGraph (Fin n)) :
    bitSize ((n : ℤ) :: adjBits G') ≤ 2 * bitSize ((n : ℤ) :: adjBits G) := by
  rw [bitSize_cons', bitSize_cons']
  have h1 := bitSize_le_two _ (adjBits_01 G')
  have h2 := length_le_bitSize (adjBits G)
  rw [length_adjBits] at h1 h2
  omega

theorem bitSize_encFinset_le (s t : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ c, f c ≤ c) (h : s ⊆ t.image f) :
    bitSize (encFinset s) ≤ bitSize (encFinset t) := by
  rw [L31.bitSize_encFinset, L31.bitSize_encFinset]
  have hc : s.card ≤ t.card := (Finset.card_le_card h).trans Finset.card_image_le
  have h1 : Nat.size s.card ≤ Nat.size t.card := Nat.size_le_size hc
  have h2 : ∑ c ∈ s, (1 + Nat.size c) ≤ ∑ c ∈ t.image f, (1 + Nat.size c) :=
    Finset.sum_le_sum_of_subset h
  have h3 : ∑ c ∈ t.image f, (1 + Nat.size c) ≤ ∑ c ∈ t, (1 + Nat.size (f c)) :=
    Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
  have h4 : ∑ c ∈ t, (1 + Nat.size (f c)) ≤ ∑ c ∈ t, (1 + Nat.size c) :=
    Finset.sum_le_sum (fun c _ => by have := Nat.size_le_size (hf c); omega)
  omega

theorem bitSize_encFinset_range (s : Finset ℕ) (D : ℕ) (h : s ⊆ Finset.range D) :
    bitSize (encFinset s) ≤ (D + 1) * (D + 2) := by
  rw [L31.bitSize_encFinset]
  have hc : s.card ≤ D := (Finset.card_le_card h).trans (by simp)
  have h1 : Nat.size s.card ≤ s.card := Nat.size_le.mpr Nat.lt_two_pow_self
  have h2 : ∑ c ∈ s, (1 + Nat.size c) ≤ ∑ _c ∈ s, (1 + D) :=
    Finset.sum_le_sum (fun c hc' => by
      have := Finset.mem_range.mp (h hc')
      have : Nat.size c ≤ c := Nat.size_le.mpr Nat.lt_two_pow_self
      omega)
  rw [Finset.sum_const, smul_eq_mul] at h2
  have : s.card * (1 + D) ≤ D * (1 + D) := Nat.mul_le_mul_right _ hc
  nlinarith

theorem bitSize_yG (I : ListInstance) (ef kp : ℕ → Prop) :
    bitSize (yG I ef kp) ≤ 2 * bitSize (encList I) := by
  unfold yG gY
  rw [L31.bitSize_encList, L31.bitSize_encList]
  have h1 := bitSize_adj_le I.G (gI (renI I) ef kp).G
  have h2 : ∑ u ∈ Finset.range (gI (renI I) ef kp).n, bitSize (encFinset (LN (gI (renI I) ef kp) u)) ≤
      ∑ u ∈ Finset.range I.n, bitSize (encFinset (LN I u)) := by
    apply Finset.sum_le_sum
    intro u _
    apply bitSize_encFinset_le _ _ (rk I) (rk_le_self I)
    rw [LN_gI, LN_renI]
    exact Finset.filter_subset _ _
  exact le_trans (Nat.add_le_add h1 h2) (by omega)

theorem bitSize_JQ (I : ListInstance) (A : Finset ℕ) (R : ℕ → Prop) :
    bitSize (encListQ (JQ I A R)) ≤ 2 * bitSize (encList I) + (bitSize (encList I) + 1) * (bitSize (encList I) + 2) := by
  rw [encListQ_JQ, L31.bitSize_append]
  have h1 := bitSize_yG I (fun _ => False) (kpA I A R)
  have h2 := bitSize_encFinset_range (QF (DC I) R) (DC I) (Finset.filter_subset _ _)
  have hD : DC I ≤ bitSize (encList I) := by
    have := DC_le_NE I; have := NE_le_zL I; have := length_le_bitSize (encList I); unfold zL at *; omega
  have : (DC I + 1) * (DC I + 2) ≤ (bitSize (encList I) + 1) * (bitSize (encList I) + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

theorem bitSize_yI (I : ListInstance) (Wl : List ℕ) (k idx : ℕ) :
    bitSize (yI I Wl k idx) ≤ 2 * bitSize (encList I) := bitSize_yG I _ _

theorem rdb_mono {α : Type*} {P : Program} {p q : Polynomial ℕ} {enc : α → List ℤ} {nv : α → ℕ}
    {Dom Yes : α → Prop} {T T' : α → ℝ} {ηY ηN : ℕ → ℝ}
    (h : RandDecidesBy P p q enc nv Dom Yes T ηY ηN) (hT : ∀ a, T a ≤ T' a) :
    RandDecidesBy P p q enc nv Dom Yes T' ηY ηN := by
  intro a hD
  obtain ⟨h1, h2, h3⟩ := h a hD
  have hB : budget p (enc a) (T a) ≤ budget p (enc a) (T' a) := by
    unfold budget; apply Nat.ceil_mono
    exact mul_le_mul_of_nonneg_left (hT a) (by positivity)
  have e1 := allRuns_extend P q (enc a) _ _ hB h1 (· = [1])
  have e0 := allRuns_extend P q (enc a) _ _ hB h1 (· = [0])
  refine ⟨e1.1, fun hy => ?_, fun hn => ?_⟩
  · rw [e1.2]; exact h2 hy
  · rw [e0.2]; exact h3 hn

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

theorem fcP (M a k e N S Tb : ℕ) (hM : 64 ≤ M) (ha : 1 ≤ a) (hk : 1 ≤ k)
    (hN : N ≤ M ^ a) (hS : S ≤ M) (hT : Tb ≤ M ^ k) (he : a + k + 1 = e := by omega) :
    forCost N S Tb ≤ M ^ e := by
  have := L31.fc_pow M 1 a k N S Tb hM le_rfl ha hk hN hS (by simpa using hT)
  subst he; simpa using this

theorem fcL (N S Tb : ℕ) : forCost N S Tb ≤ (N + 1) * (S + Tb + 12) := by
  unfold forCost; nlinarith

theorem pst (M j : ℕ) (hM : 64 ≤ M) : 64 * M ^ j ≤ M ^ (j + 1) := by
  rw [pow_succ]; nlinarith [Nat.zero_le (M ^ j)]

theorem pmo (M j j' : ℕ) (hM : 1 ≤ M) (h : j ≤ j') : M ^ j ≤ M ^ j' := Nat.pow_le_pow_right hM h

theorem pge (M j : ℕ) (hM : 1 ≤ M) (hj : 1 ≤ j) : M ≤ M ^ j := Nat.le_self_pow (by omega) M

theorem poly_costs (I : ListInstance) (k Dl r M : ℕ) (hM : 4096 ≤ M) (hL : 2 * zL I + 2 ≤ M)
    (hk : k ≤ M) (hr : r + 1 ≤ M) (hDl : Dl ≤ M) :
    CINITT I.n ≤ M ^ 4 ∧ CCOPYX (zL I) 0 ≤ M ^ 4 ∧ CSPOST I.n (zL I) ≤ M ^ 9 ∧
    CDEGP I.n ≤ M ^ 6 ∧ CLOWC I.n Dl ≤ M ^ 4 ∧ CEXS I k ≤ M ^ 9 ∧ TNX I.n k Dl r ≤ M ^ 9 ∧
    CPALS (DC I) ≤ M ^ 4 ∧ CFIN1 I ≤ M ^ 7 ∧ CPICK I.n r ≤ M ^ 4 ∧ CTBS I ≤ M ^ 8 ∧
    (2 + forCost I.n 1 (5 + 4)) ≤ M ^ 4 := by
  have h64 : 64 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hn : I.n ≤ M := by have := n_lt_zL I; omega
  have hNE : NE I ≤ M := by have := NE_le_zL I; omega
  have hD : DC I ≤ M := by have := DC_le_NE I; omega
  have hzL : zL I ≤ M := by omega
  have hM1' : ∀ z, z ≤ M → z ≤ M ^ 1 := fun z h => by simpa using h
  have hc : ∀ z, z ≤ 4096 → z ≤ M ^ 1 := fun z h => by simpa using (show z ≤ M by omega)
  have ps : ∀ j e, j + 1 = e → 64 * M ^ j ≤ M ^ e := fun j e he => he ▸ pst M j h64
  have pg : ∀ j, 1 ≤ j → M ≤ M ^ j := fun j hj => pge M j hM1 hj
  have pm : ∀ j j', j ≤ j' → M ^ j ≤ M ^ j' := fun j j' h => pmo M j j' hM1 h
  have s1 := ps 1 2 rfl
  have s2 := ps 2 3 rfl
  have s3 := ps 3 4 rfl
  have s4 := ps 4 5 rfl
  have s5 := ps 5 6 rfl
  have s6 := ps 6 7 rfl
  have s7 := ps 7 8 rfl
  have s8 := ps 8 9 rfl
  have s9 := ps 9 10 rfl
  have s10 := ps 10 11 rfl
  have s11 := ps 11 12 rfl
  have s12 := ps 12 13 rfl
  have s13 := ps 13 14 rfl
  have sM : M ^ 1 = M := pow_one M
  have hDN := DC_le_NE I
  have hNEz := NE_le_zL I
  have hnz := n_lt_zL I

  have c0 : CCONST0 I.n ≤ M ^ 3 := by
    unfold CCONST0; exact fcP M 1 1 3 _ _ _ h64 le_rfl le_rfl (hM1' _ hn) (by omega) (hc _ (by decide))
  have cIN : CINITT I.n ≤ M ^ 4 := by
    unfold CINITT; have := ps 3 4 rfl; have := pg 3 (by norm_num); simp only [Ex.size]; omega
  have cCP : CCOPYX (zL I) 0 ≤ M ^ 4 := by
    unfold CCOPYX
    have := fcP M 1 1 3 (zL I) 1 ((Ex.size (.rd (.add (.v 60) (.v 190))) + 1) + (Ex.size (.add (.v 43) (.c 1)) + 4))
      h64 le_rfl le_rfl (hM1' _ hzL) (by omega) (hc _ (by decide))
    have := ps 3 4 rfl; have := pg 3 (by norm_num); simp only [Ex.size] at *; omega
  have cMEMB : CMEMB (zL I) ≤ M ^ 4 := by
    unfold CMEMB
    have := fcP M 1 1 3 (zL I) 1 MB.cost h64 le_rfl le_rfl (hM1' _ hzL) (by omega) (hc _ (by decide))
    have : MCHK.cost ≤ 4096 := by decide
    have := ps 3 4 rfl; have := pg 3 (by norm_num); omega
  have cVB : CVB I.n (zL I) ≤ M ^ 7 := by
    unfold CVB
    have h1 := fcP M 1 4 6 I.n 1 _ h64 le_rfl (by norm_num) (hM1' _ hn) (by omega) cMEMB
    have h2 := fcP M 1 1 3 I.n 1 EDGEB.cost h64 le_rfl le_rfl (hM1' _ hn) (by omega) (hc _ (by decide))
    have h3 := fcP M 1 3 5 I.n 1 _ h64 le_rfl (by norm_num) (hM1' _ hn) (by omega) h2
    have := pm 5 6 (by norm_num); have := ps 6 7 rfl; have := pg 6 (by norm_num); omega
  have cSP : CSPOST I.n (zL I) ≤ M ^ 9 := by
    unfold CSPOST CVER; have := ps 7 8 rfl; have := ps 8 9 rfl; have := pg 7 (by norm_num); omega
  have cDG : CDEGP I.n ≤ M ^ 6 := by
    unfold CDEGP
    have h1 := fcP M 1 1 3 I.n 1 (DGB.cost + 4) h64 le_rfl le_rfl (hM1' _ hn) (by omega) (hc _ (by decide))
    have h2 := fcP M 1 4 6 I.n 1 ((2 + forCost I.n 1 (DGB.cost + 4)) + (1 + 4)) h64 le_rfl (by norm_num)
      (hM1' _ hn) (by omega) (by have := ps 3 4 rfl; have := pg 3 (by norm_num); omega)
    exact h2
  have cLW : CLOWC I.n Dl ≤ M ^ 4 := by
    unfold CLOWC
    have := fcP M 1 1 3 I.n 1 (cILE (DGr (.v 150)) (.c Dl) + 4) h64 le_rfl le_rfl (hM1' _ hn) (by omega)
      (hc _ (by simp [cILE, DGr, Ex.size]))
    have := ps 3 4 rfl; have := pg 3 (by norm_num); omega
  have cDI : CDIGP I.n k ≤ M ^ 4 := by
    unfold CDIGP
    have := fcP M 1 1 3 I.n 1 (5 + (((Ex.add (.v 73) (.v 163)).size +
      (Ex.mod (.div (.v 160) (.v 161)) (.c k)).size + 1) + 4)) h64 le_rfl le_rfl (hM1' _ hn) (by omega)
      (hc _ (by simp [Ex.size]))
    have := ps 3 4 rfl; have := pg 3 (by norm_num); omega
  have cCH : CCHCP I.n ≤ M ^ 3 := by
    unfold CCHCP; exact fcP M 1 1 3 I.n 1 TB h64 le_rfl le_rfl (hM1' _ hn) (by omega) (hc _ (by decide))
  have cKNW : TKNW I.n ≤ M ^ 4 := by
    unfold TKNW
    have := fcP M 1 1 3 I.n 1 (TKIN + 4) h64 le_rfl le_rfl (hM1' _ hn) (by omega) (hc _ (by decide))
    have : cIEQ (.v 183) (.c 0) ≤ 4096 := by decide
    have := ps 3 4 rfl; have := pg 3 (by norm_num); omega
  have cKB : TKB I.n ≤ M ^ 5 := by
    unfold TKB
    have : TKWB ≤ 4096 := by decide
    have : (EOr (.v 180)).size + (WFr (.v 182)).size + (Ex.c 1).size ≤ 4096 := by decide
    have := ps 4 5 rfl; have := pg 4 (by norm_num); omega
  have cKEP : CKEP I.n (NE I) ≤ M ^ 8 := by
    unfold CKEP
    exact fcP M 1 6 8 (NE I) 1 _ h64 le_rfl (by norm_num) (hM1' _ hNE) (by omega)
      (by have := ps 5 6 rfl; have := pg 5 (by norm_num); simp only [Ex.size]; omega)
  have cEF : CEFP I.n ≤ M ^ 3 := by
    unfold CEFP; exact fcP M 1 1 3 I.n 1 _ h64 le_rfl le_rfl (hM1' _ hn) (by omega) (hc _ (by decide))
  have cGA : CGA I.n ≤ M ^ 4 := by
    unfold CGA
    exact fcP M 2 1 4 (I.n * I.n) 3 _ h64 (by norm_num) le_rfl (by rw [pow_two]; exact Nat.mul_le_mul hn hn)
      (by omega) (hc _ (by decide))
  have cGVB : CGVB (zL I) ≤ M ^ 4 := by
    unfold CGVB
    have h1 := fcP M 1 1 3 (zL I) 1 GCB.cost h64 le_rfl le_rfl (hM1' _ hzL) (by omega) (hc _ (by decide))
    have h2 := fcP M 1 1 3 (zL I) 1 GEB.cost h64 le_rfl le_rfl (hM1' _ hzL) (by omega) (hc _ (by decide))
    have := ps 3 4 rfl; have := pg 3 (by norm_num); omega
  have cGE : CGENC I.n (zL I) ≤ M ^ 7 := by
    unfold CGENC
    have h1 := fcP M 1 4 6 I.n 1 _ h64 le_rfl (by norm_num) (hM1' _ hn) (by omega) cGVB
    have := pm 4 6 (by norm_num); have := ps 6 7 rfl; have := pg 6 (by norm_num); omega
  have cEX : CEXS I k ≤ M ^ 9 := by
    unfold CEXS
    have := pm 4 7 (by norm_num); have := pm 3 7 (by norm_num); have := ps 7 8 rfl; have := pg 7 (by norm_num); omega
  have cSEL : CSEL I.n ≤ M ^ 4 := by
    unfold CSEL
    have h1 := fcP M 1 1 3 I.n 1 (5 + 4) h64 le_rfl le_rfl (hM1' _ hn) (by omega) (hc _ (by norm_num))
    have h2 := fcP M 1 1 3 I.n 1 (2 + 6) h64 le_rfl le_rfl (hM1' _ hn) (by omega) (hc _ (by norm_num))
    have h3 := fcP M 1 1 3 I.n 1 FB.cost h64 le_rfl le_rfl (hM1' _ hn) (by omega) (hc _ (by decide))
    have := ps 3 4 rfl; have := pg 3 (by norm_num); omega
  have cAV : CAVP I.n ≤ M ^ 3 := by
    unfold CAVP; exact fcP M 1 1 3 I.n 1 _ h64 le_rfl le_rfl (hM1' _ hn) (by omega) (hc _ (by decide))
  have cTPK : TPK I.n r ≤ M ^ 8 := by
    unfold TPK
    have hA : CADDV ≤ 4096 := by decide
    have h1 := fcP M 1 5 7 r 1 (0 + CAVP I.n + (CSEL I.n + CADDV)) h64 le_rfl (by norm_num) (hM1' _ (by omega))
      (by omega) (by have := pm 3 4 (by norm_num); have := ps 4 5 rfl; have := pg 4 (by norm_num); omega)
    have := pm 4 7 (by norm_num); have := pg 4 (by norm_num); omega
  have cELB : CELIGP I.n k Dl ≤ M ^ 3 := by
    unfold CELIGP
    exact fcP M 1 1 3 I.n 1 _ h64 le_rfl le_rfl (hM1' _ hn) (by omega)
      (hc _ (by simp [CELB, cIEQ, cILE, SZr, DGr, WFr, Ex.size]))
  have cNX : TNX I.n k Dl r ≤ M ^ 9 := by
    unfold TNX
    have h1 := fcP M 1 1 3 I.n 1 (5 + 4) h64 le_rfl le_rfl (hM1' _ hn) (by omega) (hc _ (by norm_num))
    have := pm 3 7 (by norm_num); have := ps 7 8 rfl; have := ps 8 9 rfl; have := pg 7 (by norm_num); omega
  have cPAL : CPALS (DC I) ≤ M ^ 4 := by
    unfold CPALS
    have h1 := fcP M 1 1 3 (2 * DC I) 1 (2 + 6) h64 le_rfl le_rfl (hM1' _ (by omega)) (by omega) (hc _ (by norm_num))
    have h2 := fcP M 1 1 3 (DC I) 1 TPALB h64 le_rfl le_rfl (hM1' _ hD) (by omega) (hc _ (by decide))
    have := ps 3 4 rfl; have := pg 3 (by norm_num); simp only [Ex.size]; omega
  have cBR : CBRP I.n (NE I) ≤ M ^ 6 := by
    unfold CBRP
    have h1 := fcP M 1 1 3 (NE I) 1 (TBRI + 4) h64 le_rfl le_rfl (hM1' _ hNE) (by omega) (hc _ (by decide))
    exact fcP M 1 4 6 I.n 1 _ h64 le_rfl (by norm_num) (hM1' _ hn) (by omega)
      (by have : cIEQ (.v 178) (.c 0) ≤ 4096 := by decide
          have := ps 3 4 rfl; have := pg 3 (by norm_num); omega)
  have cF1 : CFIN1 I ≤ M ^ 7 := by
    unfold CFIN1
    have h1 := fcP M 1 1 3 I.n 1 (5 + 4) h64 le_rfl le_rfl (hM1' _ hn) (by omega) (hc _ (by norm_num))
    have := pm 3 5 (by norm_num); have := ps 5 6 rfl; have := pg 5 (by norm_num); simp only [Ex.size]; omega
  have cPK : CPICK I.n r ≤ M ^ 4 := by
    unfold CPICK
    have h1 := fcP M 1 1 3 I.n 1 (2 + 6) h64 le_rfl le_rfl (hM1' _ hn) (by omega) (hc _ (by norm_num))
    have h2 := fcP M 1 1 3 r 1 TMARK h64 le_rfl le_rfl (hM1' _ (by omega)) (by omega) (hc _ (by decide))
    have := ps 3 4 rfl; have := pg 3 (by norm_num); simp only [Ex.size]; omega
  have cKE : CKEPS (NE I) ≤ M ^ 3 := by
    unfold CKEPS; exact fcP M 1 1 3 (NE I) 1 _ h64 le_rfl le_rfl (hM1' _ hNE) (by omega) (hc _ (by decide))
  have cQE : CQENC (DC I) ≤ M ^ 4 := by
    unfold CQENC
    have := fcP M 1 1 3 (DC I) 1 QB.cost h64 le_rfl le_rfl (hM1' _ hD) (by omega) (hc _ (by decide))
    have := ps 3 4 rfl; have := pg 3 (by norm_num); omega
  have cTB : CTBS I ≤ M ^ 8 := by
    unfold CTBS; have := pm 3 7 (by norm_num); have := pm 4 7 (by norm_num); have := ps 7 8 rfl; omega
  have c9 : 2 + forCost I.n 1 (5 + 4) ≤ M ^ 4 := by
    have h1 := fcP M 1 1 3 I.n 1 (5 + 4) h64 le_rfl le_rfl (hM1' _ hn) (by omega) (hc _ (by norm_num))
    have := ps 2 3 rfl; have := pg 2 (by norm_num); have := pm 2 3 (by norm_num)
    omega
  exact ⟨cIN, cCP, cSP, cDG, cLW, cEX, cNX, cPAL, cF1, cPK, cTB, c9⟩

theorem ccall_le (P : Program) (B M Y : ℕ) (hP : 3 * P.length + 40 ≤ M) (hY : B + 1 ≤ Y) (hM : 4096 ≤ M) :
    CCALL P B ≤ M ^ 2 * Y := by
  unfold CCALL
  have h1 : (3 * P.length + 40) * (B + 1) ≤ M * Y := Nat.mul_le_mul hP hY
  have h2 : CPOST.cost ≤ 4096 := by decide
  have h3 : M ^ 2 * Y = M * (M * Y) := by ring
  have h4 : 64 * (M * Y) ≤ M * (M * Y) := Nat.mul_le_mul_right _ (by omega)
  have h5 : M ≤ M * Y := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem ccallv_le (P : Program) (B n L M Y : ℕ) (hP : 3 * P.length + 40 ≤ M) (hY : B + 1 ≤ Y) (hM : 4096 ≤ M)
    (hC : CSPOST n L ≤ M ^ 9) : CCALLV P B n L ≤ M ^ 10 * Y := by
  unfold CCALLV
  have h1 : (3 * P.length + 40) * (B + 1) ≤ M * Y := Nat.mul_le_mul hP hY
  have h3 : M ^ 10 * Y = M * (M ^ 9 * Y) := by ring
  have h4 : 64 * (M ^ 9 * Y) ≤ M * (M ^ 9 * Y) := Nat.mul_le_mul_right _ (by omega)
  have h5 : M ^ 9 ≤ M ^ 9 * Y := Nat.le_mul_of_pos_right _ (by omega)
  have h6 : M * Y ≤ M ^ 9 * Y := Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) M)
  have h7 : M ≤ M ^ 9 := Nat.le_self_pow (by norm_num) M
  omega

theorem trial_cost (I : ListInstance) (k Dl R0 r m ℓ : ℕ) (PSd PL PT : Program) (BS Bx Bt M : ℕ)
    (hM : 4096 ≤ M) (hL : 2 * zL I + 2 ≤ M) (hk : k ≤ M) (hk1 : 1 ≤ k) (hr : r + 1 ≤ M) (hDl : Dl ≤ M)
    (hmr : m * (r + 1) ≤ M) (hm : m + 1 ≤ M) (hℓ : ℓ + 1 ≤ M)
    (hPS : 3 * PSd.length + 40 ≤ M) (hPL : 3 * PL.length + 40 ≤ M) (hPT : 3 * PT.length + 40 ≤ M) :
    CTRIAL I k Dl R0 r m ℓ PSd PL PT BS Bx Bt ≤ M ^ 17 * (BS + k ^ (m * (r + 1)) * (Bx + 1) + Bt + 1) ∧
    KTRIAL I k r m ℓ BS Bx Bt ≤ M ^ 17 * (BS + k ^ (m * (r + 1)) * (Bx + 1) + Bt + 1) := by
  obtain ⟨cIN, cCP, cSP, cDG, cLW, cEX, cNX, cPAL, cF1, cPK, cTB, c9⟩ := poly_costs I k Dl r M hM hL hk hr hDl
  set Q := k ^ (m * (r + 1)) with hQ
  set Y := BS + Q * (Bx + 1) + Bt + 1 with hYd
  have hQ1 : 1 ≤ Q := Nat.one_le_pow _ _ (by omega)
  have hQX : Bx + 1 ≤ Q * (Bx + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hY1 : 1 ≤ Y := by omega
  have h64 : 64 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hn : I.n ≤ M := by have := n_lt_zL I; omega
  have yS : ∀ j e, j + 1 = e → 64 * (M ^ j * Y) ≤ M ^ e * Y := fun j e he => he ▸ L31.pw_step M Y j h64
  have yE : ∀ j, M ^ j ≤ M ^ j * Y := fun j => Nat.le_mul_of_pos_right _ (by omega)
  have p2 : ∀ j, 1 ≤ j → M ≤ M ^ j := fun j hj => Nat.le_self_pow (by omega) M
  have ps : ∀ j e, j + 1 = e → 64 * M ^ j ≤ M ^ e := fun j e he => he ▸ pst M j h64
  have y1 : M ^ 1 * Y = M * Y := by rw [pow_one]

  have cSE : CSEEDS I PSd BS ≤ M ^ 11 * Y := by
    unfold CSEEDS
    have := ccallv_le PSd BS I.n (zL I) M Y hPS (by omega) hM cSP
    have := yS 10 11 rfl; have := yE 4; have := L31.pw_mono M Y 4 10 hM1 (by norm_num); omega

  have cTb : CEXS I k + CCALL PL Bx + 13 ≤ M ^ 10 * (Bx + 1) := by
    have h1 := ccall_le PL Bx M (Bx + 1) hPL le_rfl hM
    have := (show 9 + 1 = 10 from rfl) ▸ L31.pw_step M (Bx + 1) 9 h64
    have := L31.pw_mono M (Bx + 1) 2 9 hM1 (by norm_num)
    have : M ^ 9 ≤ M ^ 9 * (Bx + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have := p2 9 (by norm_num)
    omega
  have cFX : forCost Q 1 (CEXS I k + CCALL PL Bx) ≤ 2 * (M ^ 10 * Y) := by
    have h1 := fcL Q 1 (CEXS I k + CCALL PL Bx)
    have h2 : (Q + 1) * (1 + (CEXS I k + CCALL PL Bx) + 12) ≤ (Q + 1) * (M ^ 10 * (Bx + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : (Q + 1) * (M ^ 10 * (Bx + 1)) ≤ 2 * (M ^ 10 * (Q * (Bx + 1))) := by
      have : (Q + 1) * (M ^ 10 * (Bx + 1)) = M ^ 10 * (Bx + 1) * Q + M ^ 10 * (Bx + 1) := by ring
      have h' : 2 * (M ^ 10 * (Q * (Bx + 1))) = M ^ 10 * (Bx + 1) * Q + M ^ 10 * (Bx + 1) * Q := by ring
      rw [this, h']
      have : M ^ 10 * (Bx + 1) ≤ M ^ 10 * (Bx + 1) * Q := Nat.le_mul_of_pos_right _ hQ1
      omega
    have h4 : M ^ 10 * (Q * (Bx + 1)) ≤ M ^ 10 * Y := Nat.mul_le_mul_left _ (by omega)
    omega
  have cKW : CKWP (m * (r + 1)) k ≤ M ^ 4 := by
    unfold CKWP
    have := fcP M 1 1 3 (m * (r + 1)) 1 ((Ex.mul (.v 169) (.c k)).size + 1) h64 le_rfl le_rfl
      (by simpa using hmr) (by omega) (by simp [Ex.size]; omega)
    have := ps 3 4 rfl; have := p2 3 (by norm_num); omega
  have cTEX : TEX I k (m * (r + 1)) Bx PL ≤ M ^ 11 * Y := by
    unfold TEX
    rw [← hQ]
    have := p2 4 (by norm_num); have := yS 10 11 rfl; have := yE 4; have := L31.pw_mono M Y 4 10 hM1 (by norm_num); omega
  have cTBD : TBODY I k Dl R0 r (m * (r + 1)) Bx PL ≤ M ^ 12 * Y := by
    unfold TBODY
    have : (Ex.v 40).size + (Ex.mul (.c R0) (.v 154)).size = 4 := by simp [Ex.size]
    have := yS 11 12 rfl; have := yE 9; have := L31.pw_mono M Y 9 11 hM1 (by norm_num)
    have := ps 6 7 rfl; have := ps 7 8 rfl; have := ps 8 9 rfl; have := ps 5 6 rfl; have := ps 4 5 rfl
    have := p2 4 (by norm_num)
    omega
  have cST : CSTEPc I k Dl R0 r (m * (r + 1)) Bx PL + 13 ≤ M ^ 15 * Y := by
    unfold CSTEPc
    have : (Ex.v 46).size + (Ex.c 0).size = 2 := by simp [Ex.size]
    have := yS 12 13 rfl; have := yS 13 14 rfl; have := yS 14 15 rfl; have := yE 12
    have := p2 12 (by norm_num)
    omega
  have cLP : forCost m (Ex.v 48).size (CSTEPc I k Dl R0 r (m * (r + 1)) Bx PL) ≤ M ^ 16 * Y := by
    have h1 := fcL m (Ex.v 48).size (CSTEPc I k Dl R0 r (m * (r + 1)) Bx PL)
    have : (Ex.v 48).size = 1 := rfl
    have h2 : (m + 1) * ((Ex.v 48).size + CSTEPc I k Dl R0 r (m * (r + 1)) Bx PL + 12) ≤ M * (M ^ 15 * Y) :=
      Nat.mul_le_mul hm (by omega)
    have h3 : M * (M ^ 15 * Y) = M ^ 16 * Y := by ring
    omega
  have cF3 : CFIN3 I PT Bt ≤ M ^ 10 * Y := by
    unfold CFIN3
    have h1 := ccall_le PT Bt M Y hPT (by omega) hM
    have := yS 9 10 rfl; have := yS 8 9 rfl; have := yE 8; have := L31.pw_mono M Y 2 8 hM1 (by norm_num)
    have := ps 4 5 rfl; have := ps 5 6 rfl; have := ps 6 7 rfl; have := ps 7 8 rfl; have := p2 4 (by norm_num)
    simp only [Ex.size]; omega
  have cFP : forCost ℓ 1 (CPICK I.n r) ≤ M ^ 6 := fcP M 1 4 6 ℓ 1 _ h64 le_rfl (by norm_num)
    (by simpa using (show ℓ ≤ M by omega)) (by omega) cPK
  have cFN : CFIN I PT r ℓ Bt ≤ M ^ 12 * Y := by
    unfold CFIN CREST
    have := yS 10 11 rfl; have := yS 11 12 rfl; have := yE 7; have := L31.pw_mono M Y 7 10 hM1 (by norm_num)
    have := ps 4 5 rfl; have := ps 5 6 rfl; have := ps 6 7 rfl
    omega
  constructor
  · unfold CTRIAL
    have : (Ex.v 46).size + (Ex.c 0).size = 2 := by simp [Ex.size]
    have : (Ex.c 0).size + (Ex.v 46).size = 2 := by simp [Ex.size]
    have := yS 15 16 rfl; have := yS 16 17 rfl; have := yE 4; have := L31.pw_mono M Y 4 15 hM1 (by norm_num)
    have := L31.pw_mono M Y 11 15 hM1 (by norm_num); have := L31.pw_mono M Y 12 15 hM1 (by norm_num)
    omega
  · unfold KTRIAL KST KPK
    rw [← hQ]
    have hD : 2 * DC I ≤ M := by have := DC_le_NE I; have := NE_le_zL I; omega
    have e1 : Q * Bx ≤ Q * (Bx + 1) := Nat.mul_le_mul_left _ (by omega)
    have e2 : I.n + r * I.n ≤ M ^ 2 := by
      have : (r + 1) * I.n ≤ M * M := Nat.mul_le_mul hr hn
      have : (r + 1) * I.n = I.n + r * I.n := by ring
      have : M ^ 2 = M * M := by ring
      omega
    have e3 : m * (Q * Bx + (I.n + r * I.n)) ≤ M * (2 * (M ^ 2 * Y)) := Nat.mul_le_mul (by omega) (by
      have := yE 2; have := L31.pw_M M Y 2 hM1 hY1 (by norm_num)
      have : Y ≤ M ^ 2 * Y := Nat.le_mul_of_pos_left Y (by positivity)
      omega)
    have e4 : M * (2 * (M ^ 2 * Y)) = 2 * (M ^ 3 * Y) := by ring
    have e5 : ℓ * I.n ≤ M * M := Nat.mul_le_mul (by omega) hn
    have e6 : M * M ≤ M ^ 2 * Y := by have := yE 2; have : M ^ 2 = M * M := (by ring); omega
    have := yS 3 4 rfl; have := L31.pw_mono M Y 4 17 hM1 (by norm_num); have := L31.pw_mono M Y 2 3 hM1 (by norm_num)
    have : Y ≤ M ^ 2 * Y := Nat.le_mul_of_pos_left Y (by positivity)
    have := p2 2 (by norm_num); have := yE 2
    simp only [Nat.add_zero, Nat.zero_add]
    omega

end KColoringFaster.ListBootstrap.BS
end


