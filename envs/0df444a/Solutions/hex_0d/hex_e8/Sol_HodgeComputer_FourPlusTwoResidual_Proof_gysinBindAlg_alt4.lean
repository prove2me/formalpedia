-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_alt4
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:19:06.694084+00:00
-- url     : https://prove2.me/submissions/a4183341-51fc-4c6f-92b6-267e1244e25b

import Definitions.hex_23.hex_42.Def_HodgeComputerFPT_GysinBindAlg_Core

set_option autoImplicit false

noncomputable section

namespace FptGysinBindAlg

open HodgeComputer.CechDeRham FptCech

universe u v

section Alt4Proof

open scoped Classical

lemma alt4_of_lt {n : ℕ} {M : Type*} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) {i j k l : Fin n}
    (hij : i < j) (hjk : j < k) (hkl : k < l) :
    alt4 F i j k l = F i j k l := by
  unfold alt4
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 4))]
  · simp [hij, hjk, hkl]
  · intro σ _ hσ
    have hnot : ¬ ((![i, j, k, l] ∘ σ) 0 < (![i, j, k, l] ∘ σ) 1 ∧
        (![i, j, k, l] ∘ σ) 1 < (![i, j, k, l] ∘ σ) 2 ∧
        (![i, j, k, l] ∘ σ) 2 < (![i, j, k, l] ∘ σ) 3) := by
      intro ⟨h01, h12, h23⟩
      have hmono : StrictMono (![i, j, k, l]) := by
        intro a b hab
        have hik := lt_trans hij hjk
        have hjl := lt_trans hjk hkl
        have hil := lt_trans hik hkl
        fin_cases a <;> fin_cases b <;> simp_all
      have hσmono : StrictMono σ := by
        intro a b hab
        have h02 := lt_trans h01 h12
        have h13 := lt_trans h12 h23
        have h03 := lt_trans h02 h23
        have hcomp : (![i, j, k, l]) (σ a) < (![i, j, k, l]) (σ b) := by
          fin_cases a <;> fin_cases b <;> simp_all [Function.comp_apply]
        exact hmono.lt_iff_lt.mp hcomp
      have hσ1 : σ = 1 := by
        ext a
        have hle : ∀ x : Fin 4, x ≤ σ x := fun x => by
          induction x using Fin.induction with
          | zero => exact Fin.zero_le _
          | succ x ih =>
            have hlt : σ x.castSucc < σ x.succ := hσmono (Fin.castSucc_lt_succ)
            have : x.1 < (σ x.succ).1 := lt_of_le_of_lt ih hlt
            exact Nat.succ_le_of_lt this
        have hge : ∀ x : Fin 4, σ x ≤ x := fun x => by
          by_contra hlt
          push Not at hlt
          have hsum_eq : ∑ y : Fin 4, (σ y).1 = ∑ y : Fin 4, y.1 :=
            Equiv.sum_comp σ (fun y : Fin 4 => y.1)
          have hsum_gt : ∑ y : Fin 4, y.1 < ∑ y : Fin 4, (σ y).1 :=
            Finset.sum_lt_sum (fun y _ => hle y) ⟨x, Finset.mem_univ x, hlt⟩
          omega
        exact le_antisymm (hge a) (hle a)
      exact hσ hσ1
    exact ite_eq_right_iff.mpr (fun h => (hnot h).elim)
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma alt4_perm {n : ℕ} {M : Type*} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n) (τ : Equiv.Perm (Fin 4)) :
    let v := ![i, j, k, l] ∘ τ
    alt4 F (v 0) (v 1) (v 2) (v 3) = (Equiv.Perm.sign τ : ℤ) • alt4 F i j k l := by
  intro v
  unfold alt4
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  have hv : ![v 0, v 1, v 2, v 3] ∘ σ = ![i, j, k, l] ∘ (τ * σ) := by
    funext a
    simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    generalize σ a = b
    fin_cases b <;> rfl
  change (if (![v 0, v 1, v 2, v 3] ∘ σ) 0 < (![v 0, v 1, v 2, v 3] ∘ σ) 1 ∧
        (![v 0, v 1, v 2, v 3] ∘ σ) 1 < (![v 0, v 1, v 2, v 3] ∘ σ) 2 ∧
        (![v 0, v 1, v 2, v 3] ∘ σ) 2 < (![v 0, v 1, v 2, v 3] ∘ σ) 3 then
      (Equiv.Perm.sign σ : ℤ) • F ((![v 0, v 1, v 2, v 3] ∘ σ) 0) ((![v 0, v 1, v 2, v 3] ∘ σ) 1)
        ((![v 0, v 1, v 2, v 3] ∘ σ) 2) ((![v 0, v 1, v 2, v 3] ∘ σ) 3)
      else 0) =
    (Equiv.Perm.sign τ : ℤ) •
      (if (![i, j, k, l] ∘ (τ * σ)) 0 < (![i, j, k, l] ∘ (τ * σ)) 1 ∧
        (![i, j, k, l] ∘ (τ * σ)) 1 < (![i, j, k, l] ∘ (τ * σ)) 2 ∧
        (![i, j, k, l] ∘ (τ * σ)) 2 < (![i, j, k, l] ∘ (τ * σ)) 3 then
      (Equiv.Perm.sign (τ * σ) : ℤ) • F ((![i, j, k, l] ∘ (τ * σ)) 0) ((![i, j, k, l] ∘ (τ * σ)) 1)
        ((![i, j, k, l] ∘ (τ * σ)) 2) ((![i, j, k, l] ∘ (τ * σ)) 3)
      else 0)
  rw [hv]
  split_ifs
  · rw [map_mul, Units.val_mul, ← mul_zsmul]
    have hsq : (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    rw [← mul_assoc, hsq, one_mul]
  · rw [smul_zero]

lemma alt4_swap01 {n : ℕ} {M : Type*} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n) :
    alt4 F j i k l = -alt4 F i j k l := by
  have h := alt4_perm F i j k l (Equiv.swap 0 1)
  have hsign : (Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1) : ℤ) = -1 := by decide
  have h0 : Equiv.swap (0 : Fin 4) 1 0 = 1 := by decide
  have h1 : Equiv.swap (0 : Fin 4) 1 1 = 0 := by decide
  have h2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
  have h3 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
  simpa only [Function.comp_apply, h0, h1, h2, h3, hsign, neg_smul, one_zsmul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h

lemma alt4_swap12 {n : ℕ} {M : Type*} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n) :
    alt4 F i k j l = -alt4 F i j k l := by
  have h := alt4_perm F i j k l (Equiv.swap 1 2)
  have hsign : (Equiv.Perm.sign (Equiv.swap (1 : Fin 4) 2) : ℤ) = -1 := by decide
  have h0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
  have h1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
  have h2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
  have h3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
  simpa only [Function.comp_apply, h0, h1, h2, h3, hsign, neg_smul, one_zsmul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h

lemma alt4_swap23 {n : ℕ} {M : Type*} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n) :
    alt4 F i j l k = -alt4 F i j k l := by
  have h := alt4_perm F i j k l (Equiv.swap 2 3)
  have hsign : (Equiv.Perm.sign (Equiv.swap (2 : Fin 4) 3) : ℤ) = -1 := by decide
  have h0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
  have h1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := by decide
  have h2 : Equiv.swap (2 : Fin 4) 3 2 = 3 := by decide
  have h3 : Equiv.swap (2 : Fin 4) 3 3 = 2 := by decide
  simpa only [Function.comp_apply, h0, h1, h2, h3, hsign, neg_smul, one_zsmul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h

lemma alt4_eq_zero_of_eq {n : ℕ} {M : Type*} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) {i j k l : Fin n}
    (h : i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l) :
    alt4 F i j k l = 0 := by
  unfold alt4
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hnot : ¬ ((![i, j, k, l] ∘ σ) 0 < (![i, j, k, l] ∘ σ) 1 ∧
      (![i, j, k, l] ∘ σ) 1 < (![i, j, k, l] ∘ σ) 2 ∧
      (![i, j, k, l] ∘ σ) 2 < (![i, j, k, l] ∘ σ) 3) := by
    intro ⟨h01, h12, h23⟩
    have hinj : Function.Injective (![i, j, k, l] ∘ σ) := by
      have hmono : StrictMono (![i, j, k, l] ∘ σ) := by
        intro a b hab
        have h02 := lt_trans h01 h12
        have h13 := lt_trans h12 h23
        have h03 := lt_trans h02 h23
        fin_cases a <;> fin_cases b <;> simp_all
      exact hmono.injective
    have hinj0 : Function.Injective (![i, j, k, l]) := by
      have : ![i, j, k, l] = (![i, j, k, l] ∘ σ) ∘ σ.symm := by funext x; simp
      rw [this]; exact hinj.comp σ.symm.injective
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by decide : (0 : Fin 4) ≠ 1) (hinj0 rfl)
    · exact (by decide : (0 : Fin 4) ≠ 2) (hinj0 rfl)
    · exact (by decide : (0 : Fin 4) ≠ 3) (hinj0 rfl)
    · exact (by decide : (1 : Fin 4) ≠ 2) (hinj0 rfl)
    · exact (by decide : (1 : Fin 4) ≠ 3) (hinj0 rfl)
    · exact (by decide : (2 : Fin 4) ≠ 3) (hinj0 rfl)
  exact ite_eq_right_iff.mpr (fun hm => (hnot hm).elim)

lemma alt4_map {n : ℕ} {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (φ : M →+ N) (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n) :
    φ (alt4 F i j k l) = alt4 (fun a b c d => φ (F a b c d)) i j k l := by
  unfold alt4; rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  dsimp only
  split_ifs
  · exact map_zsmul φ _ _
  · exact map_zero φ

/-- General alternating Čech-equality reduction on `Fin 5`:
if `α` is an alternating 3-cochain and `β` is an alternating 4-cochain on `Fin 5`, then
`δ α (i,j,k,l) = β (i,j,k,l)` for all `i j k l : Fin 5` once it holds on the 5 strictly
increasing 4-tuples `(0,1,2,3), (0,1,2,4), (0,1,3,4), (1,2,3,4), (0,2,3,4)`! -/
lemma alt3_cech_eq_alt4 {M : Type*} [AddCommGroup M]
    (α : Fin 5 → Fin 5 → Fin 5 → M) (β : Fin 5 → Fin 5 → Fin 5 → Fin 5 → M)
    (hα01 : ∀ i j k, α i j k = -α j i k)
    (hα12 : ∀ i j k, α i j k = -α i k j)
    (hαd01 : ∀ i k, α i i k = 0)
    (hβ01 : ∀ i j k l, β j i k l = -β i j k l)
    (hβ12 : ∀ i j k l, β i k j l = -β i j k l)
    (hβ23 : ∀ i j k l, β i j l k = -β i j k l)
    (hβeq : ∀ i j k l, (i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l) → β i j k l = 0)
    (P : Fin 5 → Prop)
    (h0123 : P 0 → P 1 → P 2 → P 3 → α 1 2 3 - α 0 2 3 + α 0 1 3 - α 0 1 2 = β 0 1 2 3)
    (h0124 : P 0 → P 1 → P 2 → P 4 → α 1 2 4 - α 0 2 4 + α 0 1 4 - α 0 1 2 = β 0 1 2 4)
    (h0134 : P 0 → P 1 → P 3 → P 4 → α 1 3 4 - α 0 3 4 + α 0 1 4 - α 0 1 3 = β 0 1 3 4)
    (h1234 : P 1 → P 2 → P 3 → P 4 → α 2 3 4 - α 1 3 4 + α 1 2 4 - α 1 2 3 = β 1 2 3 4)
    (h0234 : P 0 → P 2 → P 3 → P 4 → α 2 3 4 - α 0 3 4 + α 0 2 4 - α 0 2 3 = β 0 2 3 4)
    {i j k l : Fin 5} (hi : P i) (hj : P j) (hk : P k) (hl : P l) :
    α j k l - α i k l + α i j l - α i j k = β i j k l := by
  let D : Fin 5 → Fin 5 → Fin 5 → Fin 5 → M := fun a b c d =>
    (α b c d - α a c d + α a b d - α a b c) - β a b c d
  suffices hD : D i j k l = 0 from sub_eq_zero.mp hD
  have hαd12 : ∀ a b, α a b b = 0 := fun a b => by
    rw [hα01, hα12, hαd01, neg_zero, neg_zero]
  have hαd02 : ∀ a b, α a b a = 0 := fun a b => by
    rw [hα12 a b a, hαd01, neg_zero]
  have hD01 : ∀ a b c d, D b a c d = -D a b c d := fun a b c d => by
    dsimp only [D]; rw [hα01 b a d, hα01 b a c, hβ01]; abel
  have hD12 : ∀ a b c d, D a c b d = -D a b c d := fun a b c d => by
    dsimp only [D]; rw [hα01 c b d, hα12 a c b, hβ12]; abel
  have hD23 : ∀ a b c d, D a b d c = -D a b c d := fun a b c d => by
    dsimp only [D]; rw [hα12 b d c, hα12 a d c, hβ23]; abel
  have hDdiag01 : ∀ a c d, D a a c d = 0 := fun a c d => by
    dsimp only [D]; rw [hαd01 a d, hαd01 a c, hβeq a a c d (Or.inl rfl)]; abel
  have hDdiag12 : ∀ a b d, D a b b d = 0 := fun a b d => by
    dsimp only [D]; rw [hαd01 b d, hαd12 a b, hβeq a b b d (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]
    abel
  have hDdiag23 : ∀ a b c, D a b c c = 0 := fun a b c => by
    dsimp only [D]; rw [hαd12 b c, hαd12 a c, hβeq a b c c (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]
    abel
  have hord : ∀ a b c d : Fin 5, a < b → b < c → c < d → P a → P b → P c → P d → D a b c d = 0 := by
    intro a b c d hab hbc hcd ha hb hc hd
    dsimp only [D]
    have hcases : (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3) ∨
        (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 4) ∨
        (a = 0 ∧ b = 1 ∧ c = 3 ∧ d = 4) ∨
        (a = 0 ∧ b = 2 ∧ c = 3 ∧ d = 4) ∨
        (a = 1 ∧ b = 2 ∧ c = 3 ∧ d = 4) := by
      rcases a with ⟨a, ha'⟩; rcases b with ⟨b, hb'⟩; rcases c with ⟨c, hc'⟩; rcases d with ⟨d, hd'⟩
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 5).1 = 3 by rfl, show (4 : Fin 5).1 = 4 by rfl]
      change a < b at hab; change b < c at hbc; change c < d at hcd
      omega
    rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · rw [h0123 ha hb hc hd, sub_self]
    · rw [h0124 ha hb hc hd, sub_self]
    · rw [h0134 ha hb hc hd, sub_self]
    · rw [h0234 ha hb hc hd, sub_self]
    · rw [h1234 ha hb hc hd, sub_self]
  -- Sort `(i, j, k, l)` via adjacent swaps (bubble sort on 4 elements):
  have hsort3 : ∀ a b c d : Fin 5, a < b → b < c → P a → P b → P c → P d → D a b c d = 0 := by
    intro a b c d hab hbc ha hb hc hd
    rcases lt_trichotomy c d with hcd | rfl | hdc
    · exact hord a b c d hab hbc hcd ha hb hc hd
    · exact hDdiag23 a b c
    · rw [← neg_eq_zero, ← hD23]
      rcases lt_trichotomy b d with hbd | rfl | hdb
      · exact hord a b d c hab hbd hdc ha hb hd hc
      · exact hDdiag12 a b c
      · rw [← neg_eq_zero, ← hD12]
        rcases lt_trichotomy a d with had | rfl | hda
        · exact hord a d b c had hdb hbc ha hd hb hc
        · exact hDdiag01 a b c
        · rw [← neg_eq_zero, ← hD01]
          exact hord d a b c hda hab hbc hd ha hb hc
  have hsort2 : ∀ a b c d : Fin 5, a < b → P a → P b → P c → P d → D a b c d = 0 := by
    intro a b c d hab ha hb hc hd
    rcases lt_trichotomy b c with hbc | rfl | hcb
    · exact hsort3 a b c d hab hbc ha hb hc hd
    · exact hDdiag12 a b d
    · rw [← neg_eq_zero, ← hD12]
      rcases lt_trichotomy a c with hac | rfl | hca
      · exact hsort3 a c b d hac hcb ha hc hb hd
      · exact hDdiag01 a b d
      · rw [← neg_eq_zero, ← hD01]
        exact hsort3 c a b d hca hab hc ha hb hd
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hsort2 i j k l hij hi hj hk hl
  · exact hDdiag01 i k l
  · rw [← neg_eq_zero, ← hD01]
    exact hsort2 j i k l hji hj hi hk hl

/-- General alternating Čech-vanishing reduction on `Fin 6`:
an alternating 4-cochain `C` on `Fin 6` satisfies `δ C = 0` on all 5-tuples once it vanishes on
the 6 strictly increasing 5-tuples! -/
lemma alt4_cech_eq_zero_fin6 {M : Type*} [AddCommGroup M]
    (C : Fin 6 → Fin 6 → Fin 6 → Fin 6 → M)
    (h01 : ∀ i j k l, C j i k l = -C i j k l)
    (h12 : ∀ i j k l, C i k j l = -C i j k l)
    (h23 : ∀ i j k l, C i j l k = -C i j k l)
    (heq : ∀ i j k l, (i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l) → C i j k l = 0)
    (P : Fin 6 → Prop)
    (hord : ∀ a b c d e : Fin 6, a < b → b < c → c < d → d < e →
      P a → P b → P c → P d → P e →
      C b c d e - C a c d e + C a b d e - C a b c e + C a b c d = 0)
    {a b c d e : Fin 6} (ha : P a) (hb : P b) (hc : P c) (hd : P d) (he : P e) :
    C b c d e - C a c d e + C a b d e - C a b c e + C a b c d = 0 := by
  let D : Fin 6 → Fin 6 → Fin 6 → Fin 6 → Fin 6 → M := fun p q r s t =>
    C q r s t - C p r s t + C p q s t - C p q r t + C p q r s
  suffices D a b c d e = 0 from this
  have hD01 : ∀ p q r s t, D q p r s t = -D p q r s t := fun p q r s t => by
    dsimp only [D]; rw [h01 q p s t, h01 q p r t, h01 q p r s]; abel
  have hD12 : ∀ p q r s t, D p r q s t = -D p q r s t := fun p q r s t => by
    dsimp only [D]; rw [h01 r q s t, h12 p r q t, h12 p r q s]; abel
  have hD23 : ∀ p q r s t, D p q s r t = -D p q r s t := fun p q r s t => by
    dsimp only [D]; rw [h12 q s r t, h12 p s r t, h23 p q s r]; abel
  have hD34 : ∀ p q r s t, D p q r t s = -D p q r s t := fun p q r s t => by
    dsimp only [D]; rw [h23 q r t s, h23 p r t s, h23 p q t s]; abel
  have hDd01 : ∀ p r s t, D p p r s t = 0 := fun p r s t => by
    dsimp only [D]; rw [heq p p s t (Or.inl rfl), heq p p r t (Or.inl rfl),
      heq p p r s (Or.inl rfl)]; abel
  have hDd12 : ∀ p q s t, D p q q s t = 0 := fun p q s t => by
    dsimp only [D]; rw [heq q q s t (Or.inl rfl),
      heq p q q t (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      heq p q q s (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; abel
  have hDd23 : ∀ p q r t, D p q r r t = 0 := fun p q r t => by
    dsimp only [D]; rw [heq q r r t (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      heq p r r t (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      heq p q r r (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]; abel
  have hDd34 : ∀ p q r s, D p q r s s = 0 := fun p q r s => by
    dsimp only [D]
    rw [heq q r s s (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),
      heq p r s s (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),
      heq p q s s (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]
    abel
  -- Insertion sort on 5 elements:
  have hs4 : ∀ p q r s t : Fin 6, p < q → q < r → r < s → P p → P q → P r → P s → P t →
      D p q r s t = 0 := by
    intro p q r s t hpq hqr hrs hp hq hr hs ht
    rcases lt_trichotomy s t with hst | rfl | hts
    · exact hord p q r s t hpq hqr hrs hst hp hq hr hs ht
    · exact hDd34 p q r s
    · rw [← neg_eq_zero, ← hD34]
      rcases lt_trichotomy r t with hrt | rfl | htr
      · exact hord p q r t s hpq hqr hrt hts hp hq hr ht hs
      · exact hDd23 p q r s
      · rw [← neg_eq_zero, ← hD23]
        rcases lt_trichotomy q t with hqt | rfl | htq
        · exact hord p q t r s hpq hqt htr hrs hp hq ht hr hs
        · exact hDd12 p q r s
        · rw [← neg_eq_zero, ← hD12]
          rcases lt_trichotomy p t with hpt | rfl | htp
          · exact hord p t q r s hpt htq hqr hrs hp ht hq hr hs
          · exact hDd01 p q r s
          · rw [← neg_eq_zero, ← hD01]
            exact hord t p q r s htp hpq hqr hrs ht hp hq hr hs
  have hs3 : ∀ p q r s t : Fin 6, p < q → q < r → P p → P q → P r → P s → P t →
      D p q r s t = 0 := by
    intro p q r s t hpq hqr hp hq hr hs ht
    rcases lt_trichotomy r s with hrs | rfl | hsr
    · exact hs4 p q r s t hpq hqr hrs hp hq hr hs ht
    · exact hDd23 p q r t
    · rw [← neg_eq_zero, ← hD23]
      rcases lt_trichotomy q s with hqs | rfl | hsq
      · exact hs4 p q s r t hpq hqs hsr hp hq hs hr ht
      · exact hDd12 p q r t
      · rw [← neg_eq_zero, ← hD12]
        rcases lt_trichotomy p s with hps | rfl | hsp
        · exact hs4 p s q r t hps hsq hqr hp hs hq hr ht
        · exact hDd01 p q r t
        · rw [← neg_eq_zero, ← hD01]
          exact hs4 s p q r t hsp hpq hqr hs hp hq hr ht
  have hs2 : ∀ p q r s t : Fin 6, p < q → P p → P q → P r → P s → P t → D p q r s t = 0 := by
    intro p q r s t hpq hp hq hr hs ht
    rcases lt_trichotomy q r with hqr | rfl | hrq
    · exact hs3 p q r s t hpq hqr hp hq hr hs ht
    · exact hDd12 p q s t
    · rw [← neg_eq_zero, ← hD12]
      rcases lt_trichotomy p r with hpr | rfl | hrp
      · exact hs3 p r q s t hpr hrq hp hr hq hs ht
      · exact hDd01 p q s t
      · rw [← neg_eq_zero, ← hD01]
        exact hs3 r p q s t hrp hpq hr hp hq hs ht
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hs2 a b c d e hab ha hb hc hd he
  · exact hDd01 a c d e
  · rw [← neg_eq_zero, ← hD01]
    exact hs2 b a c d e hba hb ha hc hd he

end Alt4Proof

end FptGysinBindAlg

end

universe u v

theorem solution : FptGysinBindAlg.GysinBindAlgAlt4Bundle.{u, v} where
  alt4_of_lt := FptGysinBindAlg.alt4_of_lt
  alt4_swap01 := FptGysinBindAlg.alt4_swap01
  alt4_swap12 := FptGysinBindAlg.alt4_swap12
  alt4_swap23 := FptGysinBindAlg.alt4_swap23
  alt4_eq_zero_of_eq := FptGysinBindAlg.alt4_eq_zero_of_eq
  alt4_map := FptGysinBindAlg.alt4_map
  alt3_cech_eq_alt4 := FptGysinBindAlg.alt3_cech_eq_alt4
  alt4_cech_eq_zero_fin6 := FptGysinBindAlg.alt4_cech_eq_zero_fin6
