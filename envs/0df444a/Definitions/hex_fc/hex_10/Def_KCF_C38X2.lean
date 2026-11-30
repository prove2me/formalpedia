-- Prove2me | Definitions.hex_fc.hex_10.Def_KCF_C38X2
-- name    : KCF_C38X2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T01:11:19.490303+00:00
-- url     : https://prove2.me/theorems/fc1090d4-1711-4cf0-a9bc-989a8bfdf690
-- title:
--   Two-block list-coloring II: the builder program and the reduction to Theorem 3.7
-- statement:
--   The remaining phases of the RAM program that writes the encoding of the entry-palette two-block instance $f(J)$ of a list instance with block $Q$: for every entry $e$ it writes $e$, the flag $[\mathrm{val}(e)\in Q]$, and the sorted domain $V_e$ (computed by a first-occurrence test and a membership scan). The file bounds the program's cost and word size polynomially in the input size and concludes, through the preprocessing lemma for randomized decision procedures, that a procedure for two-block restricted colouring with running time $O^*(2^{|D_Q|}+2^{|D_R|})$ yields one for two-block list colouring with running time $O^*(2^{n-|A|}+2^{n-|B|})$ and the same one-sided error. It also contains the step from that statement to the form of Corollary 3.8, including the running-time bound $O^*(2^{(1-\eta)n})$ on every coin string when $|A|,|B|\ge \eta n$.
--
--   **Formalization Note** Part of a machine-checked library for the RAM model of Section 3.2.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.3, Corollary 3.8 (Two-block list-coloring), p. 11

import Mathlib
import Definitions.hex_3a.hex_51.Def_KCF_C38X1

section
open Classical

namespace KColoringFaster.ListBootstrap
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc

section
variable (J : ListQInstance)

noncomputable def Ye (e : ℕ) : List ℤ :=
  ((J.I.n : ℤ) :: adjBits J.I.G) ++ ((NE J.I : ℤ) :: (List.range e).flatMap (blkY J))

theorem Ye_succ (e : ℕ) : Ye J (e + 1) = Ye J e ++ blkY J e := by
  simp [Ye, List.range_succ, List.flatMap_append]

theorem length_memL (e : ℕ) : (memL J e).length ≤ J.I.n := by
  unfold memL; exact (List.length_filter_le _ _).trans (by simp)

theorem length_blkY (e : ℕ) : (blkY J e).length ≤ 3 + J.I.n := by
  have := length_memL J e
  simp [blkY]; omega

theorem NE_lt (J : ListQInstance) : NE J.I + J.I.n * J.I.n + J.I.n < xL J := by
  have := eN_le_xL J J.I.n le_rfl; rw [NE_eq]; exact this

theorem len_Ye (e : ℕ) (he : e ≤ NE J.I) : (Ye J e).length + 3 + J.I.n ≤ YB (xL J) := by
  have h1 : ((List.range e).flatMap (blkY J)).length ≤ e * (3 + J.I.n) := by
    rw [length_flatMap_range]
    have := Finset.sum_le_sum (s := Finset.range e) (fun i _ => length_blkY J i)
    simpa [mul_comm] using this
  have h2 := NE_lt J
  have h3 : e * (3 + J.I.n) ≤ xL J * (3 + xL J) := Nat.mul_le_mul (by omega) (by omega)
  simp only [Ye, List.length_append, List.length_cons, length_adjBits, YB]
  nlinarith

theorem YB_lt (W : ℕ) (hW : BW J W) : base J + YB (xL J) + 10 < 2 ^ W := by
  unfold BW at hW; unfold YB; nlinarith

def R1 (e : ℕ) (σ : ℕ → ℤ) : Prop := OC J σ ∧ σ 21 = e ∧ σ 39 = val J.I e

theorem R1.upd {e : ℕ} {σ : ℕ → ℤ} (h : R1 J e σ) (a : ℕ) (z : ℤ)
    (ha : (21 < a ∧ a < 64 ∧ a ≠ 30 ∧ a ≠ 31 ∧ a ≠ 32 ∧ a ≠ 34 ∧ a ≠ 36 ∧ a ≠ 37 ∧ a ≠ 39) ∨
      base J ≤ a) : R1 J e (Function.update σ a z) := by
  have hb : base J = Ob J + xL J + 16 := rfl
  have hO : Ob J = Ab J + xL J := rfl
  have hA : Ab J = iB J + xL J + 16 := rfl
  have hiB := iB_eq J
  obtain ⟨h, h21, h39⟩ := h
  refine ⟨h.upd J _ _ (by omega), ?_, ?_⟩ <;> (rw [Function.update_of_ne (by omega)]; assumption)

theorem arr_val {σ : ℕ → ℤ} (h : OC J σ) (j : ℕ) (hj : j < NE J.I) :
    σ (((Ab J : ℤ) + (j : ℤ)).toNat) = val J.I j ∧ σ (((Ob J : ℤ) + (j : ℤ)).toNat) = own J.I j := by
  rw [show ((Ab J : ℤ) + (j : ℤ)).toNat = Ab J + j by omega,
    show ((Ob J : ℤ) + (j : ℤ)).toNat = Ob J + j by omega]
  exact h.2.2.1 j hj

def EB1c : ℕ := 5 + 7

theorem eb1_ht (W : ℕ) (hW : BW J W) (e : ℕ) (he : e < NE J.I) :
    SHT W EB1 (fun σ => (OC J σ ∧ Out J (Ye J e) σ) ∧ σ 21 = e)
      (fun σ => R1 J e σ ∧ Out J (Ye J e ++ [(e : ℤ)]) σ) EB1c := by
  have hY := YB_lt J W hW
  have hL := len_Ye J e he.le
  have hb : base J = Ob J + xL J + 16 := rfl
  have hO : Ob J = Ab J + xL J := rfl
  have hA : Ab J = iB J + xL J + 16 := rfl
  have hiB := iB_eq J
  have hNE := NE_lt J
  have s1 : SHT W (.asg 39 (.rd (.add (.v 30) (.v 21))))
      (fun σ => (OC J σ ∧ Out J (Ye J e) σ) ∧ σ 21 = e)
      (fun σ => R1 J e σ ∧ Out J (Ye J e) σ) 5 := by
    apply SHT.asg (by decide)
    rintro σ ⟨⟨h, hO'⟩, h21⟩
    simp only [Ex.ok, Ex.eval, h.1.h30, h21, (arr_val J h e he).1]
    refine ⟨by norm_num, ⟨⟨by norm_num, by norm_num, by omega⟩, by omega⟩,
      ⟨h.upd J _ _ (Or.inl (by omega)), ?_, by rw [Function.update_self]⟩,
      hO'.upd J _ _ (by omega) (by omega)⟩
    rw [Function.update_of_ne (by omega)]; exact h21
  have s2 := push_ht J W (.v 21) (R1 J e) (Ye J e) (e : ℤ)
    (fun σ a w h ha => h.upd J a w (by omega))
    (fun σ h _ => ⟨show (16 : ℕ) ≤ 21 by norm_num, h.2.1⟩) (by decide) (by omega)
  exact (SHT.seq s1 s2).mono (fun _ h => h) (fun _ h => h) (by simp [EB1c, Ex.size])

noncomputable def flg (e : ℕ) : ℤ := if val J.I e ∈ J.Q then 1 else 0

theorem xq_q' {σ : ℕ → ℤ} (h : OC J σ) (j : ℕ) (hj : j < J.Q.card) :
    σ (((iB J + offN J.I J.I.n : ℕ) : ℤ) + 1 + (j : ℤ)).toNat = qs J j := by
  rw [show (((iB J + offN J.I J.I.n : ℕ) : ℤ) + 1 + (j : ℤ)).toNat = iB J + (offN J.I J.I.n + 1 + j) by omega,
    h.1.hin _ (by rw [xL_eq]; omega), xq_q J j hj]

theorem xq_q2 {σ : ℕ → ℤ} (h : OC J σ) (j : ℕ) (hj : j < J.Q.card) :
    σ (iB J + offN J.I J.I.n + 1 + j) = qs J j := by
  rw [show iB J + offN J.I J.I.n + 1 + j = iB J + (offN J.I J.I.n + 1 + j) by ring,
    h.1.hin _ (by rw [xL_eq]; omega), xq_q J j hj]

def FLGc (q : ℕ) : ℕ := 2 + forCost q 1 20 + 7

theorem flg_ht (W : ℕ) (hW : BW J W) (e : ℕ) (he : e < NE J.I) :
    SHT W FLG (fun σ => R1 J e σ ∧ Out J (Ye J e ++ [(e : ℤ)]) σ)
      (fun σ => R1 J e σ ∧ Out J (Ye J e ++ [(e : ℤ), flg J e]) σ) (FLGc J.Q.card) := by
  have hY := YB_lt J W hW
  have hL := len_Ye J e he.le
  have hb : base J = Ob J + xL J + 16 := rfl
  have hO : Ob J = Ab J + xL J := rfl
  have hA : Ab J = iB J + xL J + 16 := rfl
  have hiB := iB_eq J
  have hQL : offN J.I J.I.n + 1 + J.Q.card ≤ xL J := by rw [xL_eq]
  have hWn : W ≠ 0 := by rintro rfl; norm_num at hY
  let FI : ℕ → (ℕ → ℤ) → Prop := fun j σ => (R1 J e σ ∧ Out J (Ye J e ++ [(e : ℤ)]) σ) ∧
    σ 40 = if ∃ j' < j, qs J j' = val J.I e then 1 else 0
  have s0 : SHT W (.asg 40 (.c 0)) (fun σ => R1 J e σ ∧ Out J (Ye J e ++ [(e : ℤ)]) σ) (FI 0) 2 := by
    apply SHT.asg (by decide)
    rintro σ ⟨h, hO'⟩
    refine ⟨by norm_num, by simp [Ex.ok], ⟨h.upd J _ _ (Or.inl (by omega)), hO'.upd J _ _ (by omega) (by omega)⟩, ?_⟩
    simp [Ex.eval]
  have s1 := SHT.forL (W := W) (i := 22) (hi := .v 37) (body := FQB) (P := FI 0) (Tb := 20) J.Q.card FI
    (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ ⟨⟨h, hO'⟩, h40⟩ => ⟨⟨h.upd J _ _ (Or.inl (by omega)), hO'.upd J _ _ (by omega) (by omega)⟩,
      by rw [Function.update_of_ne (by omega)]; exact h40⟩)
    (fun j σ _ ⟨⟨h, _⟩, _⟩ => ⟨by simp [Ex.ok], by simp [Ex.eval]; exact h.1.2.2.2.2⟩)
    (fun j σ z ⟨⟨h, hO'⟩, h40⟩ => ⟨⟨h.upd J _ _ (Or.inl (by omega)), hO'.upd J _ _ (by omega) (by omega)⟩,
      by rw [Function.update_of_ne (by omega)]; exact h40⟩) ?_
  rotate_left
  · intro j hj
    refine SHT.cost_le (SHT.ifEq (T1 := 2) (T2 := 0) (by decide) (by decide) ?_ ?_ ?_) (by simp [Ex.size])
    · rintro σ ⟨⟨⟨h, _⟩, _⟩, h22⟩
      simp only [Ex.ok, Ex.eval, h.1.2.2.2.1, h22]
      exact ⟨⟨⟨⟨by norm_num, by simpa using hWn, by omega⟩, by norm_num, by omega⟩, by omega⟩, by norm_num⟩
    · apply SHT.asg (by decide)
      rintro σ ⟨⟨⟨⟨h, hO'⟩, _⟩, h22⟩, hq⟩
      simp only [Ex.eval, h.1.2.2.2.1, h22, h.2.2] at hq
      rw [show ((iB J : ℤ) + (offN J.I J.I.n : ℤ) + 1 + (j : ℤ)).toNat = iB J + offN J.I J.I.n + 1 + j by omega,
        xq_q2 J h.1 j hj] at hq
      refine ⟨by norm_num, by simp [Ex.ok]; omega, ⟨⟨h.upd J _ _ (Or.inl (by omega)),
        hO'.upd J _ _ (by omega) (by omega)⟩, ?_⟩, ?_⟩
      · rw [Function.update_self]; simp only [Ex.eval]
        rw [if_pos ⟨j, by omega, by exact_mod_cast hq⟩]
      · rw [Function.update_of_ne (by omega)]; exact h22
    · apply (SHT.skip _).mono _ (fun _ h => h) le_rfl
      rintro σ ⟨⟨⟨⟨h, hO'⟩, h40⟩, h22⟩, hq⟩
      simp only [Ex.eval, h.1.2.2.2.1, h22, h.2.2] at hq
      rw [show ((iB J : ℤ) + (offN J.I J.I.n : ℤ) + 1 + (j : ℤ)).toNat = iB J + offN J.I J.I.n + 1 + j by omega,
        xq_q2 J h.1 j hj] at hq
      refine ⟨⟨⟨h, hO'⟩, ?_⟩, h22⟩
      rw [h40]
      congr 1
      apply propext
      constructor
      · rintro ⟨j', hj', hq'⟩; exact ⟨j', by omega, hq'⟩
      · rintro ⟨j', hj', hq'⟩
        rcases Nat.lt_or_ge j' j with h' | h'
        · exact ⟨j', h', hq'⟩
        · obtain rfl : j' = j := by omega
          exact absurd (by exact_mod_cast hq') hq
  have s2 := push_ht J W (.v 40) (fun σ => R1 J e σ ∧ σ 40 = flg J e) (Ye J e ++ [(e : ℤ)]) (flg J e)
    (fun σ a w ⟨h, h40⟩ ha => ⟨h.upd J a w (by omega), by rw [Function.update_of_ne (by omega)]; exact h40⟩)
    (fun σ h _ => ⟨show (16 : ℕ) ≤ 40 by norm_num, h.2⟩) (by decide) (by simp; omega)
  refine (SHT.seq s0 (SHT.seq s1 (s2.mono (P' := fun σ => FI J.Q.card σ ∧ σ 22 = J.Q.card) ?_
    (fun _ h => ⟨h.1.1, by simpa using h.2⟩) le_rfl))).mono (fun _ h => h) (fun _ h => h) ?_
  · rintro σ ⟨⟨⟨h, hO'⟩, h40⟩, _⟩
    refine ⟨⟨h, ?_⟩, hO'⟩
    rw [h40, flg]
    congr 1
    exact propext ((mem_Q_iff J _).symm)
  · simp [FLGc, Ex.size]; omega

def R2 (e : ℕ) (σ : ℕ → ℤ) : Prop := R1 J e σ ∧ σ 41 = if IsFirst J.I e then 1 else 0

def FSTc (e : ℕ) : ℕ := 2 + forCost e 1 16

theorem fst_ht (W : ℕ) (hW : BW J W) (e : ℕ) (he : e < NE J.I) :
    SHT W FST (fun σ => R1 J e σ ∧ Out J (Ye J e ++ [(e : ℤ), flg J e]) σ)
      (fun σ => R2 J e σ ∧ Out J (Ye J e ++ [(e : ℤ), flg J e]) σ) (FSTc e) := by
  have hY := YB_lt J W hW
  have hb : base J = Ob J + xL J + 16 := rfl
  have hO : Ob J = Ab J + xL J := rfl
  have hA : Ab J = iB J + xL J + 16 := rfl
  have hiB := iB_eq J
  have hNE := NE_lt J
  have hWn : W ≠ 0 := by rintro rfl; norm_num at hY
  let FI : ℕ → (ℕ → ℤ) → Prop := fun j σ => (R1 J e σ ∧ Out J (Ye J e ++ [(e : ℤ), flg J e]) σ) ∧
    σ 41 = if ∀ j' < j, val J.I j' ≠ val J.I e then 1 else 0
  have s0 : SHT W (.asg 41 (.c 1)) (fun σ => R1 J e σ ∧ Out J (Ye J e ++ [(e : ℤ), flg J e]) σ)
      (FI 0) 2 := by
    apply SHT.asg (by decide)
    rintro σ ⟨h, hO'⟩
    refine ⟨by norm_num, by simpa [Ex.ok] using hWn,
      ⟨h.upd J _ _ (Or.inl (by omega)), hO'.upd J _ _ (by omega) (by omega)⟩, ?_⟩
    simp [Ex.eval]
  have s1 := SHT.forL (W := W) (i := 22) (hi := .v 21) (body := FFB) (P := FI 0) (Tb := 16) e FI
    (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ ⟨⟨h, hO'⟩, h41⟩ => ⟨⟨h.upd J _ _ (Or.inl (by omega)), hO'.upd J _ _ (by omega) (by omega)⟩,
      by rw [Function.update_of_ne (by omega)]; exact h41⟩)
    (fun j σ _ ⟨⟨h, _⟩, _⟩ => ⟨by simp [Ex.ok], by simp [Ex.eval]; exact h.2.1⟩)
    (fun j σ z ⟨⟨h, hO'⟩, h41⟩ => ⟨⟨h.upd J _ _ (Or.inl (by omega)), hO'.upd J _ _ (by omega) (by omega)⟩,
      by rw [Function.update_of_ne (by omega)]; exact h41⟩) ?_
  · refine (SHT.seq s0 s1).mono (fun _ h => h) ?_ (by simp [FSTc, Ex.size])
    rintro σ ⟨⟨⟨h, hO'⟩, h41⟩, _⟩
    refine ⟨⟨h, h41.trans ?_⟩, hO'⟩
    by_cases hf : IsFirst J.I e
    · rw [if_pos hf, if_pos (show ∀ j' < e, val J.I j' ≠ val J.I e from hf)]
    · rw [if_neg hf, if_neg (show ¬ ∀ j' < e, val J.I j' ≠ val J.I e from hf)]
  · intro j hj
    refine SHT.cost_le (SHT.ifEq (T1 := 2) (T2 := 0) (by decide) (by decide) ?_ ?_ ?_) (by simp [Ex.size])
    · rintro σ ⟨⟨⟨h, _⟩, _⟩, h22⟩
      simp only [Ex.ok, Ex.eval, h.1.1.h30, h22]
      exact ⟨⟨⟨by norm_num, by norm_num, by omega⟩, by omega⟩, by norm_num⟩
    · apply SHT.asg (by decide)
      rintro σ ⟨⟨⟨⟨h, hO'⟩, _⟩, h22⟩, hq⟩
      simp only [Ex.eval, h.1.1.h30, h22, (arr_val J h.1 j (by omega)).1, h.2.2] at hq
      refine ⟨by norm_num, by simp [Ex.ok], ⟨⟨h.upd J _ _ (Or.inl (by omega)),
        hO'.upd J _ _ (by omega) (by omega)⟩, ?_⟩, ?_⟩
      · rw [Function.update_self]; simp only [Ex.eval]
        rw [if_neg (fun hall => hall j (by omega) (by exact_mod_cast hq))]
      · rw [Function.update_of_ne (by omega)]; exact h22
    · apply (SHT.skip _).mono _ (fun _ h => h) le_rfl
      rintro σ ⟨⟨⟨⟨h, hO'⟩, h41⟩, h22⟩, hq⟩
      simp only [Ex.eval, h.1.1.h30, h22, (arr_val J h.1 j (by omega)).1, h.2.2] at hq
      refine ⟨⟨⟨h, hO'⟩, ?_⟩, h22⟩
      rw [h41]
      congr 1
      apply propext
      constructor
      · intro hall j' hj'
        rcases Nat.lt_or_ge j' j with h' | h'
        · exact hall j' h'
        · obtain rfl : j' = j := by omega
          intro hv; exact hq (by exact_mod_cast hv)
      · intro hall j' hj'; exact hall j' (by omega)

def R3 (e : ℕ) (σ : ℕ → ℤ) : Prop :=
  R2 J e σ ∧ σ 42 = base J + 1 + (Ye J e ++ [(e : ℤ), flg J e]).length

theorem R3.upd {e : ℕ} {σ : ℕ → ℤ} (h : R3 J e σ) (a : ℕ) (z : ℤ)
    (ha : (22 ≤ a ∧ a < 64 ∧ a ≠ 30 ∧ a ≠ 31 ∧ a ≠ 32 ∧ a ≠ 34 ∧ a ≠ 36 ∧ a ≠ 37 ∧ a ≠ 39 ∧
      a ≠ 41 ∧ a ≠ 42) ∨ base J ≤ a) : R3 J e (Function.update σ a z) := by
  have hb : base J = Ob J + xL J + 16 := rfl
  have hO : Ob J = Ab J + xL J := rfl
  have hA : Ab J = iB J + xL J + 16 := rfl
  have hiB := iB_eq J
  obtain ⟨⟨h, h41⟩, h42⟩ := h
  refine ⟨⟨h.upd J _ _ (by omega), ?_⟩, ?_⟩ <;> (rw [Function.update_of_ne (by omega)]; assumption)

theorem slot_ht (W : ℕ) (hW : BW J W) (e : ℕ) (he : e < NE J.I) :
    SHT W SLOT (fun σ => R2 J e σ ∧ Out J (Ye J e ++ [(e : ℤ), flg J e]) σ)
      (fun σ => (R3 J e σ ∧ σ 43 = 0) ∧ Out J (Ye J e ++ [(e : ℤ), flg J e] ++ [0]) σ) 8 := by
  have hY := YB_lt J W hW
  have hL := len_Ye J e he.le
  have hb : base J = Ob J + xL J + 16 := rfl
  have hO : Ob J = Ab J + xL J := rfl
  have hA : Ab J = iB J + xL J + 16 := rfl
  have hiB := iB_eq J
  have hWn : W ≠ 0 := by rintro rfl; norm_num at hY
  apply SHT.of_wp (by decide) _ (by decide)
  rintro σ ⟨⟨h, h41⟩, hO'⟩
  have h38 := hO'.1
  simp only [SLOT, wp, Ex.ok, Ex.eval]
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rw [Function.update_of_ne (by norm_num), h38]
  refine ⟨⟨by norm_num, by simpa using hWn, by simp; omega⟩, by norm_num, by simp [Ex.ok], ?_⟩
  have hOs := (hO'.skip0 J).upd J 42 ((base J : ℤ) + 1 + ((Ye J e ++ [(e : ℤ), flg J e]).length : ℤ))
    (by omega) (by omega)
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact ((h.upd J _ _ (Or.inl (by omega))).upd J _ _ (Or.inl (by omega))).upd J _ _ (Or.inl (by omega))
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]; exact h41
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
  · rw [Function.update_self]
  · have e1 : Function.update (Function.update (Function.update σ 42
        ((base J : ℤ) + 1 + ((Ye J e ++ [(e : ℤ), flg J e]).length : ℤ))) 38
        ((base J : ℤ) + 1 + ((Ye J e ++ [(e : ℤ), flg J e]).length : ℤ) + 1)) 43 0 =
        Function.update (Function.update (Function.update σ 38
          (((base J + 1 + (Ye J e ++ [(e : ℤ), flg J e]).length : ℕ) : ℤ) + 1)) 42
          ((base J : ℤ) + 1 + ((Ye J e ++ [(e : ℤ), flg J e]).length : ℤ))) 43 0 := by
      rw [Function.update_comm (show (42 : ℕ) ≠ 38 by norm_num)]; push_cast; rfl
    rw [e1]
    exact hOs.upd J _ _ (by omega) (by omega)

noncomputable def mp (e u : ℕ) : List ℕ :=
  (List.range u).filter fun w => decide (IsFirst J.I e ∧ val J.I e ∈ LN J.I w)

theorem mp_succ (e u : ℕ) : mp J e (u + 1) =
    mp J e u ++ (if IsFirst J.I e ∧ val J.I e ∈ LN J.I u then [u] else []) := by
  unfold mp; rw [List.range_succ, List.filter_append]
  split_ifs with h <;> simp [h]

theorem length_mp (e u : ℕ) : (mp J e u).length ≤ u := by
  unfold mp; exact (List.length_filter_le _ _).trans (by simp)

theorem found_iff (u c : ℕ) :
    (∃ j' < NE J.I, own J.I j' = u ∧ val J.I j' = c) ↔ c ∈ LN J.I u := by
  constructor
  · rintro ⟨j', hj', ho, hv⟩; rw [← ho, ← hv]; exact val_mem J.I j' hj'
  · intro h; obtain ⟨e, he, hv, ho⟩ := exists_idx J.I c u h; exact ⟨e, he, ho, hv⟩

noncomputable def A1 (e : ℕ) : List ℤ := Ye J e ++ [(e : ℤ), flg J e]

def MI (e u : ℕ) (σ : ℕ → ℤ) : Prop :=
  (R3 J e σ ∧ σ 43 = (mp J e u).length) ∧ Out J (A1 J e ++ [0] ++ (mp J e u).map (fun w : ℕ => (w : ℤ))) σ

theorem MI.upd {e u : ℕ} {σ : ℕ → ℤ} (h : MI J e u σ) (a : ℕ) (z : ℤ)
    (ha : 22 ≤ a ∧ a < 64 ∧ a ≠ 30 ∧ a ≠ 31 ∧ a ≠ 32 ∧ a ≠ 34 ∧ a ≠ 36 ∧ a ≠ 37 ∧ a ≠ 38 ∧ a ≠ 39 ∧
      a ≠ 41 ∧ a ≠ 42 ∧ a ≠ 43) : MI J e u (Function.update σ a z) := by
  obtain ⟨⟨h1, h43⟩, hO'⟩ := h
  refine ⟨⟨h1.upd J _ _ (Or.inl (by omega)), by rw [Function.update_of_ne (by omega)]; exact h43⟩,
    hO'.upd J _ _ (by omega) (by omega)⟩

def MJBc : ℕ := 30

noncomputable def fnd (e u j : ℕ) : ℤ :=
  if ∃ j' < j, own J.I j' = u ∧ val J.I j' = val J.I e then (if IsFirst J.I e then 1 else 0) else 0

theorem mjb_ht (W : ℕ) (hW : BW J W) (e u j : ℕ) (hu : u < J.I.n) (hj : j < NE J.I) :
    SHT W MJB (fun σ => ((MI J e u σ ∧ σ 23 = u) ∧ σ 44 = fnd J e u j) ∧ σ 22 = j)
      (fun σ => ((MI J e u σ ∧ σ 23 = u) ∧ σ 44 = fnd J e u (j + 1)) ∧ σ 22 = j) MJBc := by
  have hY := YB_lt J W hW
  have hb : base J = Ob J + xL J + 16 := rfl
  have hO : Ob J = Ab J + xL J := rfl
  have hA : Ab J = iB J + xL J + 16 := rfl
  have hiB := iB_eq J
  have hNE := NE_lt J
  have hstep : ∀ (P : ℕ → Prop), ¬ P j → ((∃ j' < j + 1, P j') ↔ ∃ j' < j, P j') := fun P hP => by
    constructor
    · rintro ⟨j', hj', hP'⟩
      rcases Nat.lt_or_ge j' j with h' | h'
      · exact ⟨j', h', hP'⟩
      · obtain rfl : j' = j := by omega
        exact absurd hP' hP
    · rintro ⟨j', hj', hP'⟩; exact ⟨j', by omega, hP'⟩
  have hskip : ∀ σ, ((MI J e u σ ∧ σ 23 = u) ∧ σ 44 = fnd J e u j) ∧ σ 22 = j →
      ¬ (own J.I j = u ∧ val J.I j = val J.I e) →
      ((MI J e u σ ∧ σ 23 = u) ∧ σ 44 = fnd J e u (j + 1)) ∧ σ 22 = j := by
    rintro σ ⟨⟨h1, h44⟩, h22⟩ hn
    refine ⟨⟨h1, ?_⟩, h22⟩
    rw [h44, fnd, fnd]
    congr 1
    exact propext (hstep (fun j' => own J.I j' = u ∧ val J.I j' = val J.I e) hn).symm
  refine SHT.cost_le (SHT.ifEq (T1 := 16) (T2 := 0) (by decide) (by decide) ?_ ?_ ?_) (by simp [Ex.size, MJBc])
  · rintro σ ⟨⟨⟨h, _⟩, _⟩, h22⟩
    simp only [Ex.ok, Ex.eval, h.1.1.1.1.1.1.h31, h22]
    exact ⟨⟨⟨by norm_num, by norm_num, by omega⟩, by omega⟩, by norm_num⟩
  · refine SHT.cost_le (SHT.ifEq (T1 := 2) (T2 := 0) (by decide) (by decide) ?_ ?_ ?_) (by simp [Ex.size])
    · rintro σ ⟨⟨⟨⟨h, _⟩, _⟩, h22⟩, _⟩
      simp only [Ex.ok, Ex.eval, h.1.1.1.1.1.1.h30, h22]
      exact ⟨⟨⟨by norm_num, by norm_num, by omega⟩, by omega⟩, by norm_num⟩
    · apply SHT.asg (by decide)
      rintro σ ⟨⟨⟨⟨⟨h, h23⟩, h44⟩, h22⟩, ho⟩, hv⟩
      simp only [Ex.eval, h.1.1.1.1.1.1.h31, h.1.1.1.1.1.1.h30, h22, h23, (arr_val J h.1.1.1.1.1 j hj).1,
        (arr_val J h.1.1.1.1.1 j hj).2, h.1.1.1.1.2.2] at ho hv
      refine ⟨by norm_num, by simp [Ex.ok], ⟨⟨h.upd J _ _ (by omega), by
        rw [Function.update_of_ne (by omega)]; exact h23⟩, ?_⟩, by
        rw [Function.update_of_ne (by omega)]; exact h22⟩
      rw [Function.update_self]; simp only [Ex.eval]
      rw [h.1.1.1.2, fnd, if_pos (show ∃ j' < j + 1, own J.I j' = u ∧ val J.I j' = val J.I e from
        ⟨j, by omega, by exact_mod_cast ho, by exact_mod_cast hv⟩)]
    · apply (SHT.skip _).mono _ (fun _ h => h) le_rfl
      rintro σ ⟨⟨hh, ho⟩, hv⟩
      have h := hh.1.1.1; have h23 := hh.1.1.2; have h22 := hh.2
      simp only [Ex.eval, h.1.1.1.1.1.1.h31, h.1.1.1.1.1.1.h30, h22, h23, (arr_val J h.1.1.1.1.1 j hj).1,
        (arr_val J h.1.1.1.1.1 j hj).2, h.1.1.1.1.2.2] at ho hv
      exact hskip σ hh (fun ⟨_, h2⟩ => hv (by exact_mod_cast h2))
  · apply (SHT.skip _).mono _ (fun _ h => h) le_rfl
    rintro σ ⟨hh, ho⟩
    have h := hh.1.1.1; have h23 := hh.1.1.2; have h22 := hh.2
    simp only [Ex.eval, h.1.1.1.1.1.1.h31, h22, h23, (arr_val J h.1.1.1.1.1 j hj).2] at ho
    exact hskip σ hh (fun ⟨h1, _⟩ => ho (by exact_mod_cast h1))

theorem MI.oc {e u : ℕ} {σ : ℕ → ℤ} (h : MI J e u σ) : OC J σ := h.1.1.1.1.1

def MUBc (N : ℕ) : ℕ := 2 + forCost N 1 MJBc + 19

theorem mub_ht (W : ℕ) (hW : BW J W) (e u : ℕ) (he : e < NE J.I) (hu : u < J.I.n) :
    SHT W MUB (fun σ => MI J e u σ ∧ σ 23 = u) (fun σ => MI J e (u + 1) σ ∧ σ 23 = u)
      (MUBc (NE J.I)) := by
  have hY := YB_lt J W hW
  have hL := len_Ye J e he.le
  have hb : base J = Ob J + xL J + 16 := rfl
  have hO : Ob J = Ab J + xL J := rfl
  have hA : Ab J = iB J + xL J + 16 := rfl
  have hiB := iB_eq J
  have hNE := NE_lt J
  have hWn : W ≠ 0 := by rintro rfl; norm_num at hY
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun j σ => (MI J e u σ ∧ σ 23 = u) ∧ σ 44 = fnd J e u j
  have t0 : SHT W (.asg 44 (.c 0)) (fun σ => MI J e u σ ∧ σ 23 = u) (Inv 0) 2 := by
    apply SHT.asg (by decide)
    rintro σ ⟨h, h23⟩
    refine ⟨by norm_num, by simp [Ex.ok], ⟨h.upd J _ _ (by omega), by
      rw [Function.update_of_ne (by omega)]; exact h23⟩, ?_⟩
    rw [Function.update_self]; simp [Ex.eval, fnd]
  have t1 := SHT.forL (W := W) (i := 22) (hi := .v 34) (body := MJB) (P := Inv 0) (Tb := MJBc)
    (NE J.I) Inv (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ ⟨⟨h, h23⟩, h44⟩ => ⟨⟨h.upd J _ _ (by omega), by rw [Function.update_of_ne (by omega)]; exact h23⟩,
      by rw [Function.update_of_ne (by omega)]; exact h44⟩)
    (fun j σ _ ⟨⟨h, _⟩, _⟩ => ⟨by simp [Ex.ok], by simp [Ex.eval]; exact (h.oc J).2.1⟩)
    (fun j σ z ⟨⟨h, h23⟩, h44⟩ => ⟨⟨h.upd J _ _ (by omega), by rw [Function.update_of_ne (by omega)]; exact h23⟩,
      by rw [Function.update_of_ne (by omega)]; exact h44⟩)
    (fun j hj => mjb_ht J W hW e u j hu hj)
  have hmem : fnd J e u (NE J.I) = 1 ↔ (IsFirst J.I e ∧ val J.I e ∈ LN J.I u) := by
    rw [← found_iff J u (val J.I e)]
    unfold fnd
    by_cases h1 : ∃ j' < NE J.I, own J.I j' = u ∧ val J.I j' = val J.I e
    · by_cases h2 : IsFirst J.I e <;> simp [h1, h2]
    · simp [h1]
  have hlen := length_mp J e u
  have hpush := push_ht J W (.v 23) (fun σ => (R3 J e σ ∧ σ 43 = (mp J e u).length) ∧ σ 23 = u)
    (A1 J e ++ [0] ++ (mp J e u).map (fun w : ℕ => (w : ℤ))) (u : ℤ)
    (fun σ a w ⟨⟨h, h43⟩, h23⟩ ha => ⟨⟨h.upd J _ _ (by omega), by rw [Function.update_of_ne (by omega)]; exact h43⟩,
      by rw [Function.update_of_ne (by omega)]; exact h23⟩)
    (fun σ h _ => ⟨show (16 : ℕ) ≤ 23 by norm_num, h.2⟩) (by decide)
    (by simp only [A1, List.length_append, List.length_map, List.length_cons, List.length_nil,
      List.length_singleton] at hL ⊢; omega)
  have t3 : SHT W (.asg 43 (.add (.v 43) (.c 1)))
      (fun σ => ((R3 J e σ ∧ σ 43 = (mp J e u).length) ∧ σ 23 = u) ∧
        Out J (A1 J e ++ [0] ++ (mp J e u).map (fun w : ℕ => (w : ℤ)) ++ [(u : ℤ)]) σ)
      (fun σ => ((R3 J e σ ∧ σ 43 = (mp J e u).length + 1) ∧ σ 23 = u) ∧
        Out J (A1 J e ++ [0] ++ (mp J e u).map (fun w : ℕ => (w : ℤ)) ++ [(u : ℤ)]) σ) 4 := by
    apply SHT.asg (by decide)
    rintro σ ⟨⟨⟨h, h43⟩, h23⟩, hO'⟩
    simp only [Ex.ok, Ex.eval, h43]
    refine ⟨by norm_num, ⟨by norm_num, by simpa using hWn, by omega⟩, ⟨⟨h.upd J _ _ (Or.inl (by omega)), ?_⟩,
      by rw [Function.update_of_ne (by omega)]; exact h23⟩, hO'.upd J _ _ (by omega) (by omega)⟩
    rw [Function.update_self]
  have t2 : SHT W (St.ifEq (.v 44) (.c 1) (.seq (PUSH (.v 23)) (.asg 43 (.add (.v 43) (.c 1)))) .skip)
      (fun σ => Inv (NE J.I) σ ∧ σ 22 = NE J.I) (fun σ => MI J e (u + 1) σ ∧ σ 23 = u) 19 := by
    refine SHT.cost_le (SHT.ifEq (T1 := 11) (T2 := 0) (by decide) (by decide) ?_ ?_ ?_) (by simp [Ex.size])
    · intro σ _; exact ⟨by simp [Ex.ok], by simpa [Ex.ok] using hWn⟩
    · intro σ hσ
      obtain ⟨⟨⟨⟨⟨⟨h, h43⟩, hO'⟩, h23⟩, h44⟩, _⟩, heq⟩ := id hσ
      have hM : IsFirst J.I e ∧ val J.I e ∈ LN J.I u := by
        rw [← hmem]; simp only [Ex.eval] at heq; rw [h44] at heq; exact_mod_cast heq
      have hmp : mp J e (u + 1) = mp J e u ++ [u] := by rw [mp_succ, if_pos hM]
      refine ((SHT.seq hpush t3).mono (P' := fun σ => (Inv (NE J.I) σ ∧ σ 22 = NE J.I) ∧
        Ex.eval σ (.v 44) = Ex.eval σ (.c 1)) ?_ ?_ (by simp [Ex.size])) σ hσ
      · rintro σ' ⟨⟨⟨⟨⟨⟨h, h43⟩, hO'⟩, h23⟩, _⟩, _⟩, _⟩; exact ⟨⟨⟨h, h43⟩, h23⟩, hO'⟩
      · rintro σ' ⟨⟨⟨h, h43⟩, h23⟩, hO'⟩
        refine ⟨⟨⟨h, ?_⟩, ?_⟩, h23⟩
        · rw [h43, hmp]; simp
        · rw [hmp, List.map_append, ← List.append_assoc]; exact hO'
    · apply (SHT.skip _).mono _ (fun _ h => h) le_rfl
      rintro σ ⟨⟨⟨⟨⟨⟨h, h43⟩, hO'⟩, h23⟩, h44⟩, _⟩, hne⟩
      have hM : ¬ (IsFirst J.I e ∧ val J.I e ∈ LN J.I u) := by
        rw [← hmem]; simp only [Ex.eval] at hne; rw [h44] at hne; exact_mod_cast hne
      have hmp : mp J e (u + 1) = mp J e u := by rw [mp_succ, if_neg hM]; simp
      exact ⟨⟨⟨h, by rw [hmp]; exact h43⟩, by rw [hmp]; exact hO'⟩, h23⟩
  exact (SHT.seq t0 (SHT.seq t1 t2)).mono (fun _ h => h) (fun _ h => h) (by simp only [MUBc, Ex.size]; omega)

def MEMc (n N : ℕ) : ℕ := forCost n 1 (MUBc N) + 3

theorem mem_ht (W : ℕ) (hW : BW J W) (e : ℕ) (he : e < NE J.I) :
    SHT W MEM (fun σ => (R3 J e σ ∧ σ 43 = 0) ∧ Out J (A1 J e ++ [0]) σ)
      (fun σ => (OC J σ ∧ Out J (Ye J (e + 1)) σ) ∧ σ 21 = e) (MEMc J.I.n (NE J.I)) := by
  have hY := YB_lt J W hW
  have hb : base J = Ob J + xL J + 16 := rfl
  have hO : Ob J = Ab J + xL J := rfl
  have hA : Ab J = iB J + xL J + 16 := rfl
  have hiB := iB_eq J
  have hNE := NE_lt J
  have s1 := SHT.forL (W := W) (i := 23) (hi := .v 32) (body := MUB)
    (P := fun σ => (R3 J e σ ∧ σ 43 = 0) ∧ Out J (A1 J e ++ [0]) σ) (Tb := MUBc (NE J.I))
    J.I.n (MI J e) (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ ⟨⟨h, h43⟩, hO'⟩ => MI.upd J ⟨⟨h, by simpa [mp] using h43⟩, by simpa [mp] using hO'⟩ _ _ (by omega))
    (fun j σ _ h => ⟨by simp [Ex.ok], by simp [Ex.eval]; exact (h.oc J).1.h32⟩)
    (fun j σ z h => h.upd J _ _ (by omega))
    (fun u hu => mub_ht J W hW e u he hu)
  have s2 : SHT W (.wr (.v 42) (.v 43)) (fun σ => MI J e J.I.n σ ∧ σ 23 = J.I.n)
      (fun σ => (OC J σ ∧ Out J (Ye J (e + 1)) σ) ∧ σ 21 = e) 3 := by
    apply SHT.wr (by decide) (by decide)
    rintro σ ⟨⟨⟨h, h43⟩, hO'⟩, _⟩
    have h42 := h.2
    simp only [Ex.ok, Ex.eval, h42]
    refine ⟨by norm_num, by norm_num, by omega, ?_⟩
    rw [show ((base J : ℤ) + 1 + ((Ye J e ++ [(e : ℤ), flg J e]).length : ℤ)).toNat =
      base J + 1 + (A1 J e).length by simp [A1]; omega]
    refine ⟨⟨(h.1.1.1.upd J _ _ (Or.inr (by omega))), ?_⟩, ?_⟩
    · have : Ye J (e + 1) = A1 J e ++ [((mp J e J.I.n).length : ℤ)] ++
          (mp J e J.I.n).map (fun w : ℕ => (w : ℤ)) := by
        rw [Ye_succ, A1, blkY]
        simp only [List.append_assoc, List.cons_append, List.nil_append, flg]
        rfl
      rw [this, h43]; exact hO'.set J _
    · rw [Function.update_of_ne (by simp [A1]; omega)]; exact h.1.1.2.1
  exact (SHT.seq s1 s2).mono (fun _ h => h) (fun _ h => h) (by simp [MEMc, Ex.size])

theorem fc_mono {N N' S T : ℕ} (h : N ≤ N') : forCost N S T ≤ forCost N' S T := by
  unfold forCost; have := Nat.mul_le_mul_right (T + 4 + (1 + (S + 2)) + 2) h; omega

def EBc (n N q : ℕ) : ℕ := EB1c + (FLGc q + (FSTc N + (8 + MEMc n N)))

theorem eb_ht (W : ℕ) (hW : BW J W) (e : ℕ) (he : e < NE J.I) :
    SHT W EB (fun σ => (OC J σ ∧ Out J (Ye J e) σ) ∧ σ 21 = e)
      (fun σ => (OC J σ ∧ Out J (Ye J (e + 1)) σ) ∧ σ 21 = e) (EBc J.I.n (NE J.I) J.Q.card) := by
  have h1 := eb1_ht J W hW e he
  have h2 := flg_ht J W hW e he
  have h3 := fst_ht J W hW e he
  have h4 := slot_ht J W hW e he
  have h5 := mem_ht J W hW e he
  refine (SHT.seq h1 (SHT.seq h2 (SHT.seq h3 (SHT.seq h4 h5)))).mono (fun _ h => h) (fun _ h => h) ?_
  simp only [EBc, FSTc]
  have := fc_mono (S := 1) (T := 16) he.le
  omega

end

end KColoringFaster.ListBootstrap
end

section
open Classical

namespace KColoringFaster.ListBootstrap
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc

section
variable (J : ListQInstance)

def FINc : ℕ := 7

noncomputable def BLDc : ℕ :=
  PARc J + ((QSc + 4 + HDRc - 4 + 3) + (forCost (J.I.n * J.I.n) 3 13 +
    (7 + (forCost (NE J.I) 1 (EBc J.I.n (NE J.I) J.Q.card) + FINc))))

theorem bld_ht (W : ℕ) (hW : BW J W) :
    SHT W BLD (PreS (encListQ J)) (BuildPost (encTwoBlock (fQ J)) (base J)) (BLDc J) := by
  have hY := YB_lt J W hW
  have hb : base J = Ob J + xL J + 16 := rfl
  have hO : Ob J = Ab J + xL J := rfl
  have hA : Ab J = iB J + xL J + 16 := rfl
  have hiB := iB_eq J
  have hNE := NE_lt J
  have hWn : W ≠ 0 := by rintro rfl; norm_num at hY
  have p1 := parse_ht J W hW
  have p2 := qs_hdr_ht J W hW
  have p3 := copy_ht J W hW
  have hYh0 : Yh J 0 = [(J.I.n : ℤ)] := by simp [Yh]
  have hYh : Yh J (J.I.n * J.I.n) = (J.I.n : ℤ) :: adjBits J.I.G := by
    simp [Yh, List.take_of_length_le, length_adjBits]
  have hL0 := len_Ye J 0 (Nat.zero_le _)
  have hYe0 : Ye J 0 = Yh J (J.I.n * J.I.n) ++ [(NE J.I : ℤ)] := by rw [hYh]; simp [Ye]
  have p4 := push_ht J W (.v 34) (OC J) (Yh J (J.I.n * J.I.n)) (NE J.I : ℤ)
    (fun σ a w h ha => h.upd J a w (by omega))
    (fun σ h _ => ⟨show (16 : ℕ) ≤ 34 by norm_num, h.2.1⟩) (by decide)
    (by have : (Yh J (J.I.n * J.I.n)).length + 1 = (Ye J 0).length := by rw [hYe0]; simp
        omega)
  have p5 := SHT.forL (W := W) (i := 21) (hi := .v 34) (body := EB)
    (P := fun σ => OC J σ ∧ Out J (Ye J 0) σ) (Tb := EBc J.I.n (NE J.I) J.Q.card)
    (NE J.I) (fun e σ => OC J σ ∧ Out J (Ye J e) σ) (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ ⟨h, hO'⟩ => ⟨h.upd J _ _ (Or.inl (by omega)), hO'.upd J _ _ (by omega) (by omega)⟩)
    (fun j σ _ ⟨h, _⟩ => ⟨by simp [Ex.ok], by simp [Ex.eval]; exact h.2.1⟩)
    (fun j σ z ⟨h, hO'⟩ => ⟨h.upd J _ _ (Or.inl (by omega)), hO'.upd J _ _ (by omega) (by omega)⟩)
    (fun e he => eb_ht J W hW e he)
  have hLY := len_Ye J (NE J.I) le_rfl
  have p6 : SHT W FIN (fun σ => (OC J σ ∧ Out J (Ye J (NE J.I)) σ) ∧ σ 21 = NE J.I)
      (BuildPost (encTwoBlock (fQ J)) (base J)) FINc := by
    apply SHT.cost_le (SHT.wr (by decide) (by decide) _) (by simp [FINc, Ex.size])
    rintro σ ⟨⟨h, h38, hout, hz⟩, _⟩
    have h20 := h.1.h20
    simp only [Ex.ok, Ex.eval, h20, h38]
    refine ⟨by norm_num, ⟨⟨by norm_num, by norm_num, by omega⟩, by simpa using hWn, by omega⟩, by omega, ?_⟩
    rw [show ((base J : ℕ) : ℤ).toNat = base J by simp, enc_fQ]
    change BuildPost (Ye J (NE J.I)) (base J) _
    refine ⟨by rw [Function.update_of_ne (by omega)]; exact h20, by rw [Function.update_self]; push_cast; ring,
      fun j hj => ?_, fun j hj => ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact hout j hj
    · rw [Function.update_of_ne (by omega), show base J + j = base J + 1 + (j - 1) by omega]
      exact hz _ (by omega)
  have q2 := p2.mono (Q' := fun σ => OC J σ ∧ Out J (Yh J 0) σ) (fun _ h => h)
    (fun σ h => by rw [hYh0]; exact h) le_rfl
  have q4 := p4.mono (P' := fun σ => (OC J σ ∧ Out J (Yh J (J.I.n * J.I.n)) σ) ∧ σ 21 = J.I.n * J.I.n)
    (Q' := fun σ => OC J σ ∧ Out J (Ye J 0) σ) (fun σ h => h.1)
    (fun σ h => by rw [hYe0]; exact h) le_rfl
  exact (SHT.seq p1 (SHT.seq q2 (SHT.seq p3 (SHT.seq q4 (SHT.seq p5 p6))))).mono (fun _ h => h)
    (fun _ h => h) (by simp [BLDc, Ex.size])

theorem forCost_le' (N S Tb : ℕ) : forCost N S Tb ≤ 7 + S + N * (Tb + S + 10) := by
  unfold forCost; nlinarith

theorem bldc_le : BLDc J ≤ 400 * (xL J + 1) ^ 3 := by
  have hNE := NE_lt J
  have hq : J.Q.card ≤ xL J := by rw [xL_eq]; omega
  obtain ⟨L, hL⟩ : ∃ L, L = xL J := ⟨_, rfl⟩
  rw [← hL] at hNE hq ⊢
  have hn : J.I.n ≤ L := by nlinarith
  have hE : NE J.I ≤ L := by omega
  have hnn : J.I.n * J.I.n ≤ L := by omega
  have f1 := forCost_le' L 1 19
  have f2 := forCost_le' J.I.n 1 (PVc L)
  have f3 := forCost_le' (J.I.n * J.I.n) 3 13
  have f4 := forCost_le' (NE J.I) 1 MJBc
  have f5 := forCost_le' J.I.n 1 (MUBc (NE J.I))
  have f6 := forCost_le' J.Q.card 1 20
  have f7 := forCost_le' (NE J.I) 1 16
  have f8 := forCost_le' (NE J.I) 1 (EBc J.I.n (NE J.I) J.Q.card)
  have g1 : PVc L ≤ 17 + 30 * L := by unfold PVc PKc at *; omega
  have g2 : PARc J ≤ 38 + L * (28 + 30 * L) := by
    have : J.I.n * (PVc L + 1 + 10) ≤ L * (28 + 30 * L) := Nat.mul_le_mul hn (by omega)
    unfold PARc; rw [← hL]; omega
  have g3 : MUBc (NE J.I) ≤ 29 + 41 * L := by
    have : NE J.I * (MJBc + 1 + 10) ≤ L * 41 := Nat.mul_le_mul hE (by simp [MJBc])
    unfold MUBc; omega
  have g4 : MEMc J.I.n (NE J.I) ≤ 11 + L * (40 + 41 * L) := by
    have : J.I.n * (MUBc (NE J.I) + 1 + 10) ≤ L * (40 + 41 * L) := Nat.mul_le_mul hn (by omega)
    unfold MEMc; omega
  have g5 : FLGc J.Q.card ≤ 17 + 31 * L := by
    have : J.Q.card * (20 + 1 + 10) ≤ L * 31 := Nat.mul_le_mul hq le_rfl
    unfold FLGc; omega
  have g6 : FSTc (NE J.I) ≤ 10 + 27 * L := by
    have : NE J.I * (16 + 1 + 10) ≤ L * 27 := Nat.mul_le_mul hE le_rfl
    unfold FSTc; omega
  have g7 : EBc J.I.n (NE J.I) J.Q.card ≤ 58 + 98 * L + 41 * L * L := by
    unfold EBc EB1c; nlinarith
  have g8 : NE J.I * (EBc J.I.n (NE J.I) J.Q.card + 1 + 10) ≤ L * (69 + 98 * L + 41 * L * L) :=
    Nat.mul_le_mul hE (by omega)
  have g9 : J.I.n * J.I.n * (13 + 3 + 10) ≤ L * 26 := Nat.mul_le_mul hnn le_rfl
  unfold BLDc QSc HDRc FINc
  nlinarith

theorem natAbs_le_of_mem_enc (z : ℤ) (hz : z ∈ encTwoBlock (fQ J)) : z.natAbs ≤ xL J := by
  have hNE := NE_lt J
  have hn : J.I.n ≤ xL J := by nlinarith
  rw [enc_fQ] at hz
  simp only [List.mem_append, List.mem_cons] at hz
  rcases hz with (rfl | hz) | (rfl | hz)
  · simp; omega
  · simp only [adjBits, List.mem_flatMap, List.mem_map] at hz
    obtain ⟨_, _, _, _, rfl⟩ := hz
    split_ifs <;> simp <;> omega
  · simp; omega
  · simp only [List.mem_flatMap, List.mem_range] at hz
    obtain ⟨e, he, hz⟩ := hz
    simp only [blkY, List.mem_append, List.mem_cons, List.mem_map, List.mem_nil_iff, or_false] at hz
    rcases hz with (rfl | rfl) | (rfl | ⟨u, hu, rfl⟩)
    · simp; omega
    · split_ifs <;> simp <;> omega
    · have := length_memL J e; simp; omega
    · have : u < J.I.n := by
        unfold memL at hu; simp only [List.mem_filter, List.mem_range] at hu; exact hu.1
      simp; omega

theorem bitSize_le_of_forall' (l : List ℤ) (B : ℕ) (h : ∀ z ∈ l, z.natAbs ≤ B) :
    bitSize l ≤ l.length * (1 + B) := by
  unfold bitSize
  have : ∀ y ∈ l.map (fun z => 1 + Nat.size z.natAbs), y ≤ 1 + B := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    have h1 := h z hz
    have h2 : Nat.size z.natAbs ≤ z.natAbs := Nat.size_le.mpr Nat.lt_two_pow_self
    omega
  have := List.sum_le_card_nsmul _ _ this
  simpa [mul_comm] using this

theorem bitSize_enc_le : bitSize (encTwoBlock (fQ J)) ≤ 400 * (xL J + 1) ^ 3 := by
  have h1 := bitSize_le_of_forall' _ _ (natAbs_le_of_mem_enc J)
  have h2 := len_Ye J (NE J.I) le_rfl
  have h3 : (encTwoBlock (fQ J)).length = (Ye J (NE J.I)).length := by rw [enc_fQ]; rfl
  have h4 : (encTwoBlock (fQ J)).length * (1 + xL J) ≤ YB (xL J) * (1 + xL J) :=
    Nat.mul_le_mul_right _ (by omega)
  unfold YB at h4
  nlinarith

theorem base_le : base J + 4 * (xL J + 4) * (xL J + 4) + 100 ≤ 400 * (xL J + 1) ^ 3 := by
  have hb : base J = Ob J + xL J + 16 := rfl
  have hO : Ob J = Ab J + xL J := rfl
  have hA : Ab J = iB J + xL J + 16 := rfl
  have hiB := iB_eq J
  have h1 : 1 ≤ xL J := by rw [xL_eq]; omega
  obtain ⟨M, hM⟩ : ∃ M, M = xL J + 1 := ⟨_, rfl⟩
  have e1 : 4 * (xL J + 4) * (xL J + 4) ≤ 64 * (M * M) := by
    have : xL J + 4 ≤ 4 * M := by omega
    nlinarith
  have e2 : M * M ≤ M ^ 3 := by
    have : 1 ≤ M := by omega
    calc M * M = M * M * 1 := by ring
      _ ≤ M * M * M := Nat.mul_le_mul_left _ this
      _ = M ^ 3 := by ring
  have e3 : M ≤ M * M := Nat.le_mul_of_pos_left _ (by omega)
  rw [hb, hO, hA, hiB, ← hM]; omega

theorem xL_le_bitSize : xL J ≤ bitSize (encListQ J) := length_le_bitSize _

end

noncomputable def r38 : Polynomial ℕ := Polynomial.C 400 * (Polynomial.X + 1) ^ 3

theorem r38_eval (s : ℕ) : r38.eval s = 400 * (s + 1) ^ 3 := by simp [r38]

theorem r38_mono (J : ListQInstance) : 400 * (xL J + 1) ^ 3 ≤ r38.eval (bitSize (encListQ J)) := by
  rw [r38_eval]
  have := xL_le_bitSize J
  have : (xL J + 1) ^ 3 ≤ (bitSize (encListQ J) + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  omega

theorem cor38_rd
    (h37 : RandDecides encTwoBlock TwoBlockInstance.n (fun _ => True) TwoBlockInstance.Yes
      (fun I => (2 : ℝ) ^ I.DQ.card + (2 : ℝ) ^ I.DR.card) (expErr 1) zeroErr) :
    RandDecides encListQ (fun J => J.I.n) (fun _ => True) (fun J => ListColorable J.I)
      (fun J => (2 : ℝ) ^ (J.I.n - J.supportedQ.card) + (2 : ℝ) ^ (J.I.n - J.supportedR.card))
      (expErr 1) zeroErr := by
  refine randDecides_of_build encListQ (fun J => J.I.n) (fun _ => True) (fun J => ListColorable J.I)
    _ encTwoBlock TwoBlockInstance.n (fun _ => True) TwoBlockInstance.Yes _ (expErr 1) zeroErr
    fQ BLD base BLDc r38 (fun J _ => ⟨trivial, fQ_yes J, rfl, ?_⟩) (fun J _ => ?_) (fun J _ => ?_)
    (fun J _ => (bitSize_enc_le J).trans (r38_mono J))
    (fun J _ => ⟨?_, ?_⟩) (fun J _ => (bldc_le J).trans (r38_mono J)) (fun J W _ hW => bld_ht J W ?_) h37
  · simp only [card_DQ, card_DR]; ring
  · have : (1 : ℝ) ≤ (2 : ℝ) ^ (J.I.n - J.supportedQ.card) := one_le_pow₀ (by norm_num)
    have : (0 : ℝ) ≤ (2 : ℝ) ^ (J.I.n - J.supportedR.card) := by positivity
    linarith
  · show 1 ≤ xL J
    rw [xL_eq]; omega
  · have hb : base J = Ob J + xL J + 16 := rfl
    have hO : Ob J = Ab J + xL J := rfl
    have hA : Ab J = iB J + xL J + 16 := rfl
    have hiB := iB_eq J
    omega
  · have := base_le J; have := r38_mono J; omega
  · unfold BW
    have := base_le J; have := r38_mono J
    have : W < 2 ^ W := Nat.lt_two_pow_self
    omega

theorem budget_two (p : Polynomial ℕ) (x : List ℤ) (T : ℝ) :
    budget (Polynomial.C 2 * p) x T = budget p x (2 * T) := by
  unfold budget; congr 1; simp [Polynomial.eval_mul]; ring

theorem budget_le_of (p : Polynomial ℕ) (x : List ℤ) (T T' : ℝ) (h : T ≤ T') :
    budget p x T ≤ budget p x T' := by
  unfold budget
  apply Nat.ceil_mono
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem runBounded_mono_B {P : Program} {O : Oracle} {c : ℕ → Bool} {I : List ℤ} {B B' : ℕ}
    {q : Polynomial ℕ} {e : ℕ} (h : RunBounded P O c I B q e) (hB : B ≤ B') :
    RunBounded P O c I B' q e := by
  obtain ⟨⟨t, h1, h2⟩, h3⟩ := h
  exact ⟨⟨t, h1, by omega⟩, h3⟩

theorem pow_sub_le (n s : ℕ) (η : ℝ) (hs : η * n ≤ s) (hsn : s ≤ n) :
    (2 : ℝ) ^ (n - s) ≤ (2 : ℝ) ^ ((1 - η) * n) := by
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Nat.cast_sub hsn]; linarith

theorem card_filter_le_n (n : ℕ) (p : Fin n → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card ≤ n := by
  have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) p
  simpa using this

theorem cor38_of
    (h : RandDecides encListQ (fun J => J.I.n) (fun _ => True) (fun J => ListColorable J.I)
      (fun J => (2 : ℝ) ^ (J.I.n - J.supportedQ.card) + (2 : ℝ) ^ (J.I.n - J.supportedR.card))
      (expErr 1) zeroErr) :
    ∃ (P : Program) (p q : Polynomial ℕ),
      RandDecidesBy P p q encListQ (fun J => J.I.n) (fun _ => True) (fun J => ListColorable J.I)
        (fun J => (2 : ℝ) ^ (J.I.n - J.supportedQ.card) + (2 : ℝ) ^ (J.I.n - J.supportedR.card))
        (expErr 1) zeroErr ∧
      ∀ (η : ℝ) (J : ListQInstance),
        η * J.I.n ≤ J.supportedQ.card → η * J.I.n ≤ J.supportedR.card →
          ∀ c : Fin (budget p (encListQ J)
              ((2 : ℝ) ^ (J.I.n - J.supportedQ.card) + (2 : ℝ) ^ (J.I.n - J.supportedR.card))) →
              Bool,
            RunBounded P noOracle (extendCoins c) (encListQ J)
              (budget p (encListQ J) ((2 : ℝ) ^ ((1 - η) * J.I.n))) q 0 := by
  obtain ⟨P, p, q, hP⟩ := h
  refine ⟨P, Polynomial.C 2 * p, q, ?_, ?_⟩
  · have h2 := hP.mono_T (T' := fun J => 2 * ((2 : ℝ) ^ (J.I.n - J.supportedQ.card) +
      (2 : ℝ) ^ (J.I.n - J.supportedR.card))) (fun J _ => by
        have : (0 : ℝ) ≤ (2 : ℝ) ^ (J.I.n - J.supportedQ.card) + (2 : ℝ) ^ (J.I.n - J.supportedR.card) := by
          positivity
        linarith)
    intro J hJ
    simp only [budget_two]
    exact h2 J hJ
  · intro η J hQ hR c
    obtain ⟨B, hB⟩ : ∃ B, B = budget p (encListQ J)
      ((2 : ℝ) ^ (J.I.n - J.supportedQ.card) + (2 : ℝ) ^ (J.I.n - J.supportedR.card)) := ⟨_, rfl⟩
    have hAR0 := (hP J trivial).1
    beta_reduce at hAR0
    rw [← hB] at hAR0
    have hAR := hAR0 (restrictCoins B (extendCoins c))
    have hrun := run_eq_of_bounded P noOracle _ (extendCoins c) (encListQ J) B q 0 hAR
      (fun i hi => extendCoins_restrict B _ i hi)
    have hRB : RunBounded P noOracle (extendCoins c) (encListQ J) B q 0 := by
      obtain ⟨⟨t, h1, h2⟩, h3⟩ := hAR
      refine ⟨⟨t, ?_, ?_⟩, fun t j => ?_⟩
      · rw [hrun]; exact h1
      · rw [hrun]; exact h2
      · rw [hrun]; exact h3 t j
    apply runBounded_mono_B hRB
    rw [budget_two, hB]
    apply budget_le_of
    have e1 := pow_sub_le J.I.n J.supportedQ.card η hQ (card_filter_le_n _ _)
    have e2 := pow_sub_le J.I.n J.supportedR.card η hR (card_filter_le_n _ _)
    linarith

end KColoringFaster.ListBootstrap
end


