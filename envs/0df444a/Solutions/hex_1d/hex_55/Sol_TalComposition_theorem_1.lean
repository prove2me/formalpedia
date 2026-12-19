-- Prove2me | solution 1 for TalComposition.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T08:58:08.304029+00:00
-- url     : https://prove2.me/submissions/e851e2db-fd04-4866-a8e0-5a1aa08d882f

import Mathlib

open scoped BigOperators
open Finset

namespace TalK

set_option linter.unusedSectionVars false

/-! ## Characters and low degree over an arbitrary finite index type -/

def sg (b : Bool) : ℚ := if b then -1 else 1

theorem sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

theorem sg_xor (a b : Bool) : sg (xor a b) = sg a * sg b := by cases a <;> cases b <;> simp [sg]

theorem sg_pm (b : Bool) : sg b = 1 ∨ sg b = -1 := by cases b <;> simp [sg]

theorem sg_inj {a b : Bool} (h : sg a = sg b) : a = b := by
  cases a <;> cases b <;> simp [sg] at h ⊢ <;> norm_num at h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the ±1 character on coordinates `S` -/
def chi (S : Finset ι) (x : ι → Bool) : ℚ := ∏ i ∈ S, sg (x i)

theorem chi_univ_form (S : Finset ι) (x : ι → Bool) :
    chi S x = ∏ i, (if i ∈ S then sg (x i) else 1) := by
  rw [Finset.prod_ite_mem, Finset.univ_inter]; rfl

theorem chi_mul (S T : Finset ι) (x : ι → Bool) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  rw [chi_univ_form, chi_univ_form, chi_univ_form, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [hs, ht, Finset.mem_symmDiff, sg_sq]

theorem chi_empty (x : ι → Bool) : chi (∅ : Finset ι) x = 1 := by simp [chi]

theorem chi_sq (S : Finset ι) (x : ι → Bool) : chi S x * chi S x = 1 := by
  rw [chi_mul]; simp [chi_empty]

theorem sum_chi (S : Finset ι) :
    ∑ x : ι → Bool, chi S x = if S = ∅ then (2:ℚ) ^ Fintype.card ι else 0 := by
  simp_rw [chi_univ_form]
  rw [← Fintype.prod_sum (fun i b => (if i ∈ S then sg b else (1:ℚ)))]
  simp only [Fintype.sum_bool]
  split_ifs with hS
  · subst hS; simp [Finset.prod_const]; norm_num
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi, sg]

theorem sum_chi_mul (S T : Finset ι) :
    ∑ x : ι → Bool, chi S x * chi T x = if S = T then (2:ℚ) ^ Fintype.card ι else 0 := by
  simp_rw [chi_mul, sum_chi]
  simp

/-- `F` has (real) degree at most `d`: it lies in the span of the characters of size `≤ d`. -/
def LowDeg (d : ℕ) : Submodule ℚ ((ι → Bool) → ℚ) :=
  Submodule.span ℚ {F | ∃ S : Finset ι, S.card ≤ d ∧ F = chi S}

theorem chi_mem {d : ℕ} (S : Finset ι) (h : S.card ≤ d) : chi S ∈ LowDeg (ι := ι) d :=
  Submodule.subset_span ⟨S, h, rfl⟩

theorem lowDeg_mono {d e : ℕ} (h : d ≤ e) : LowDeg (ι := ι) d ≤ LowDeg e := by
  apply Submodule.span_mono
  rintro F ⟨S, hS, rfl⟩; exact ⟨S, hS.trans h, rfl⟩

theorem const_mem (d : ℕ) (c : ℚ) : (fun _ => c) ∈ LowDeg (ι := ι) d := by
  have : (fun _ : ι → Bool => c) = c • chi (∅ : Finset ι) := by
    funext x; simp [chi_empty]
  rw [this]; exact Submodule.smul_mem _ _ (chi_mem _ (by simp))

theorem lowDeg_mul {d e : ℕ} {F G : (ι → Bool) → ℚ} (hF : F ∈ LowDeg (ι := ι) d)
    (hG : G ∈ LowDeg (ι := ι) e) : F * G ∈ LowDeg (ι := ι) (d + e) := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨S, hS, rfl⟩ := hF
    induction hG using Submodule.span_induction with
    | mem G hG =>
      obtain ⟨T, hT, rfl⟩ := hG
      have : chi S * chi T = chi (symmDiff S T) := by funext x; exact chi_mul S T x
      rw [this]
      apply chi_mem
      exact (Finset.card_le_card (symmDiff_le_sup (a := S) (b := T))).trans
        ((Finset.card_union_le S T).trans (by omega))
    | zero => simp
    | add G1 G2 _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
    | smul c G _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
  | zero => simp
  | add F1 F2 _ _ h1 h2 => rw [add_mul]; exact Submodule.add_mem _ h1 h2
  | smul c F _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

/-- Fourier coefficients above the degree vanish. -/
theorem coef_vanish {d : ℕ} {F : (ι → Bool) → ℚ} (hF : F ∈ LowDeg (ι := ι) d)
    (S : Finset ι) (hS : d < S.card) : ∑ x, chi S x * F x = 0 := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨T, hT, rfl⟩ := hF
    rw [sum_chi_mul, if_neg]; rintro rfl; omega
  | zero => simp
  | add F1 F2 _ _ h1 h2 => simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, h1, h2, add_zero]
  | smul c F _ h =>
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show ∑ x, chi S x * (c * F x) = c * ∑ x, chi S x * F x by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring), h, mul_zero]

/-! ## Composition: degrees multiply -/

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- block composition `(f ∘ g)(x) = f(g(x¹), …, g(xⁿ))` -/
def comp (f : (ι → Bool) → Bool) (g : (κ → Bool) → Bool) : (ι × κ → Bool) → Bool :=
  fun x => f (fun i => g (fun j => x (i, j)))

/-- lifting a function of block `i` -/
def lift (i : ι) : ((κ → Bool) → ℚ) →ₗ[ℚ] ((ι × κ → Bool) → ℚ) where
  toFun G := fun x => G (fun j => x (i, j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lift_mem {d : ℕ} (i : ι) {G : (κ → Bool) → ℚ} (hG : G ∈ LowDeg (ι := κ) d) :
    lift i G ∈ LowDeg (ι := ι × κ) d := by
  induction hG using Submodule.span_induction with
  | mem G hG =>
    obtain ⟨S, hS, rfl⟩ := hG
    have : lift i (chi S) = chi (S.map ⟨fun j => (i, j), fun a b h => by simpa using h⟩) := by
      funext x; simp only [lift, chi, LinearMap.coe_mk, AddHom.coe_mk, Finset.prod_map]; rfl
    rw [this]; exact chi_mem _ (by simpa using hS)
  | zero => simp
  | add G1 G2 _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul c G _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

/-- substitution of block values into a function of `ι` -/
def subst (g : (κ → Bool) → Bool) : ((ι → Bool) → ℚ) →ₗ[ℚ] ((ι × κ → Bool) → ℚ) where
  toFun F := fun x => F (fun i => g (fun j => x (i, j)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem comp_lowDeg {df dg : ℕ} (f : (ι → Bool) → Bool) (g : (κ → Bool) → Bool)
    (hf : (fun y => sg (f y)) ∈ LowDeg (ι := ι) df)
    (hg : (fun z => sg (g z)) ∈ LowDeg (ι := κ) dg) :
    (fun x => sg (comp f g x)) ∈ LowDeg (ι := ι × κ) (df * dg) := by
  have hsub : ∀ F ∈ LowDeg (ι := ι) df, subst g F ∈ LowDeg (ι := ι × κ) (df * dg) := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨T, hT, rfl⟩ := hF
      have e : subst g (chi T) = ∏ i ∈ T, lift i (fun z => sg (g z)) := by
        funext x; simp [subst, lift, chi, Finset.prod_apply]
      rw [e]
      have hp : ∀ T : Finset ι, ∏ i ∈ T, lift i (fun z => sg (g z)) ∈
          LowDeg (ι := ι × κ) (T.card * dg) := by
        intro T
        induction T using Finset.induction_on with
        | empty => rw [Finset.prod_empty, Finset.card_empty, zero_mul]; exact const_mem (ι := ι × κ) 0 1
        | insert a T ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
          have := lowDeg_mul (lift_mem a hg) ih
          exact lowDeg_mono (by nlinarith) this
      exact lowDeg_mono (Nat.mul_le_mul_right dg hT) (hp T)
    | zero => simp
    | add F1 F2 _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
    | smul c F _ h => rw [map_smul]; exact Submodule.smul_mem _ c h
  exact hsub _ hf


/-! ## Affinity on subcubes and minimal restriction size -/

def Agree (F : Finset ι) (a x : ι → Bool) : Prop := ∀ i ∈ F, x i = a i

/-- `f` restricted to the subcube `{x : x = a on F}` is affine over `𝔽₂` (a parity or its negation,
constants included). -/
def AffOn (f : (ι → Bool) → Bool) (F : Finset ι) (a : ι → Bool) : Prop :=
  ∃ (w : Finset ι) (c : Bool), ∀ x, Agree F a x → sg (f x) = sg c * chi w x

/-- `mr(f) ≥ r`: no restriction fixing fewer than `r` coordinates makes `f` affine. -/
def MrGe (f : (ι → Bool) → Bool) (r : ℕ) : Prop :=
  ∀ (F : Finset ι) (a : ι → Bool), F.card < r → ¬ AffOn f F a

theorem exists_sg {q : ℚ} (h : q = 1 ∨ q = -1) : ∃ c, sg c = q := by
  rcases h with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

theorem prod_sg_pm (s : Finset ι) (h : ι → ℚ) (hh : ∀ i, h i = 1 ∨ h i = -1) :
    (∏ i ∈ s, h i) = 1 ∨ (∏ i ∈ s, h i) = -1 := by
  refine Finset.prod_induction _ (fun v => v = 1 ∨ v = -1) ?_ (Or.inl rfl) (fun i _ => hh i)
  rintro a b (rfl | rfl) (rfl | rfl) <;> norm_num

theorem aff_of_const {f : (ι → Bool) → Bool} {F : Finset ι} {a : ι → Bool}
    (h : ∀ x, Agree F a x → f x = f a) : AffOn f F a :=
  ⟨∅, f a, fun x hx => by rw [h x hx, chi_empty, mul_one]⟩

theorem agree_self (F : Finset ι) (a : ι → Bool) : Agree F a a := fun _ _ => rfl

theorem sg_pow (b : Bool) (k : ℕ) : sg b ^ k = if Odd k then sg b else 1 := by
  rcases Nat.even_or_odd k with h | h
  · rw [if_neg (Nat.not_odd_iff_even.mpr h)]
    obtain ⟨m, rfl⟩ := h
    rw [← two_mul, pow_mul, sq, sg_sq, one_pow]
  · rw [if_pos h]
    obtain ⟨m, rfl⟩ := h
    rw [pow_succ, pow_mul, sq, sg_sq, one_pow, one_mul]

/-- Tal, Lemma 3.1(8) (with `C_min(g) ≥ mr(g)`): `mr(f ∘ g) ≥ mr(f) · mr(g)`. -/
theorem comp_mr {f : (ι → Bool) → Bool} {g : (κ → Bool) → Bool} {r s : ℕ}
    (hf : MrGe f r) (hg : MrGe g s) : MrGe (comp f g) (r * s) := by
  intro F a hF ⟨w, c, hw⟩
  classical
  -- blocks
  set Fi : ι → Finset κ := fun i => (F.filter (fun p => p.1 = i)).image Prod.snd with hFi
  have memFi : ∀ i j, j ∈ Fi i ↔ (i, j) ∈ F := by
    intro i j; simp only [hFi, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨i', j'⟩, ⟨h1, h2⟩, rfl⟩; simp only at h2; subst h2; exact h1
    · intro h; exact ⟨(i, j), ⟨h, rfl⟩, rfl⟩
  have cardFi : ∀ i, (Fi i).card = (F.filter (fun p => p.1 = i)).card := by
    intro i
    apply Finset.card_image_of_injOn
    rintro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 (h : j1 = j2)
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at h1 h2
    rw [h1.2, h2.2, h]
  have sumFi : ∑ i, (Fi i).card = F.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_congr rfl (fun i _ => cardFi i)
  set ai : ι → κ → Bool := fun i j => a (i, j) with hai
  -- constant blocks
  set G := Finset.univ.filter (fun i => ∀ u, Agree (Fi i) (ai i) u → g u = g (ai i)) with hG
  have hGcard : G.card < r := by
    have hbig : ∀ i ∈ G, s ≤ (Fi i).card := by
      intro i hi
      by_contra hlt; push Not at hlt
      simp only [hG, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hg (Fi i) (ai i) hlt (aff_of_const hi)
    have h1 : s * G.card ≤ ∑ i ∈ G, (Fi i).card := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hbig
    have h2 : ∑ i ∈ G, (Fi i).card ≤ ∑ i, (Fi i).card :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ G)
    by_contra hge; push Not at hge
    have : r * s ≤ s * G.card := by rw [mul_comm]; exact Nat.mul_le_mul_left s hge
    omega
  -- the two witnesses per block
  have hφ : ∀ i, ∃ φ0 φ1 : κ → Bool, Agree (Fi i) (ai i) φ0 ∧ Agree (Fi i) (ai i) φ1 ∧
      (i ∉ G → g φ0 = false ∧ g φ1 = true) ∧ (i ∈ G → φ0 = ai i ∧ φ1 = ai i) := by
    intro i
    by_cases hi : i ∈ G
    · exact ⟨ai i, ai i, agree_self _ _, agree_self _ _, fun h => absurd hi h, fun _ => ⟨rfl, rfl⟩⟩
    · have : ∃ u, Agree (Fi i) (ai i) u ∧ g u ≠ g (ai i) := by
        by_contra hno; push Not at hno
        exact hi (by simp only [hG, Finset.mem_filter, Finset.mem_univ, true_and]; exact hno)
      obtain ⟨u, hu, hne⟩ := this
      cases hgu : g u
      · have h2 : g (ai i) = true := by
          rw [hgu] at hne; cases h : g (ai i) <;> simp_all
        exact ⟨u, ai i, hu, agree_self _ _, fun _ => ⟨hgu, h2⟩, fun h => absurd h hi⟩
      · have h2 : g (ai i) = false := by
          rw [hgu] at hne; cases h : g (ai i) <;> simp_all
        exact ⟨ai i, u, agree_self _ _, hu, fun _ => ⟨h2, hgu⟩, fun h => absurd h hi⟩
  choose φ0 φ1 hφ0 hφ1 hfree hfix using hφ
  set b : ι → Bool := fun i => g (ai i) with hb
  set M : (ι → Bool) → (ι × κ → Bool) :=
    fun y p => if y p.1 then φ1 p.1 p.2 else φ0 p.1 p.2 with hM
  have hMagree : ∀ y, Agree F a (M y) := by
    intro y p hp
    obtain ⟨i, j⟩ := p
    have hj : j ∈ Fi i := (memFi i j).mpr hp
    simp only [hM]
    split_ifs
    · exact hφ1 i j hj
    · exact hφ0 i j hj
  have hMcomp : ∀ y, Agree G b y → comp f g (M y) = f y := by
    intro y hy
    simp only [comp]
    congr 1
    funext i
    have e : (fun j => M y (i, j)) = if y i then φ1 i else φ0 i := by
      funext j; simp only [hM]; split_ifs <;> rfl
    rw [e]
    by_cases hi : i ∈ G
    · obtain ⟨h0, h1⟩ := hfix i hi
      rw [hy i hi, show (if b i = true then φ1 i else φ0 i) = ai i by split_ifs <;> simp [h0, h1]]
    · obtain ⟨h0, h1⟩ := hfree i hi
      cases y i <;> simp [h0, h1]
  -- the induced affine form on f
  set δ : ι × κ → Bool := fun p => xor (φ0 p.1 p.2) (φ1 p.1 p.2) with hδ
  have hsgM : ∀ y p, sg (M y p) = sg (φ0 p.1 p.2) * sg (y p.1 && δ p) := by
    intro y p
    simp only [hM, hδ]
    cases y p.1 <;> cases φ0 p.1 p.2 <;> cases φ1 p.1 p.2 <;> simp [sg]
  set C0 : ℚ := ∏ p ∈ w, sg (φ0 p.1 p.2) with hC0
  set w' : Finset ι := ((w.filter (fun p => δ p = true)).image Prod.fst).filter
    (fun i => Odd ((w.filter (fun p => δ p = true)).filter (fun p => p.1 = i)).card) with hw'
  have hchiM : ∀ y, chi w (M y) = C0 * chi w' y := by
    intro y
    simp only [chi]
    rw [Finset.prod_congr rfl (fun p _ => hsgM y p), Finset.prod_mul_distrib]
    congr 1
    have e1 : ∏ p ∈ w, sg (y p.1 && δ p) = ∏ p ∈ w.filter (fun p => δ p = true), sg (y p.1) := by
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl (fun p _ => ?_)
      cases δ p <;> simp [sg]
    rw [e1, Finset.prod_comp (fun i => sg (y i)) Prod.fst]
    simp_rw [sg_pow]
    rw [hw', Finset.prod_filter]
  apply hf G b hGcard
  obtain ⟨c', hc'⟩ := exists_sg (q := sg c * C0) (by
    rcases sg_pm c with h | h <;> rcases prod_sg_pm w (fun p => sg (φ0 p.1 p.2))
      (fun p => sg_pm _) with h' | h' <;> simp only [hC0] <;> rw [h, h'] <;> norm_num)
  refine ⟨w', c', fun y hy => ?_⟩
  rw [← hMcomp y hy, hw _ (hMagree y), hchiM, hc']
  ring


/-! ## The Walsh–Hadamard inner-product function `WHIP_n` (Tal, Example 4.1) -/

theorem chi_pm (S : Finset ι) (x : ι → Bool) : chi S x = 1 ∨ chi S x = -1 :=
  prod_sg_pm S (fun i => sg (x i)) (fun i => sg_pm _)

theorem sg_decide {q : ℚ} (h : q = 1 ∨ q = -1) : sg (decide (q = -1)) = q := by
  rcases h with rfl | rfl <;> norm_num [sg]

theorem sg_and (a b : Bool) : sg (a && b) = (1 + sg a + sg b - sg a * sg b) / 2 := by
  cases a <;> cases b <;> simp [sg] <;> norm_num

section WHIP

variable (n : ℕ)

abbrev Pn := Fin n × Bool
abbrev Vn := Pn n → Bool

theorem card_Vn : Fintype.card (Vn n) = 2 ^ (2 * n) := by
  simp [Fintype.card_fun, Fintype.card_prod, mul_comm]

variable {n}

/-- coordinates `k` of the WH matrix column-vectors having a `1` at position `p` -/
def Kp (p : Pn n) : Finset (Vn n) := Finset.univ.filter (fun k => k p = true)

/-- `(WH · x)_p = ⊕_k k_p x_k` -/
def WH (x : Vn n → Bool) (p : Pn n) : Bool := decide (chi (Kp p) x = -1)

/-- `IP_n(y) = ⊕_i y_{(i,0)} y_{(i,1)}` -/
def IP (y : Pn n → Bool) : Bool := decide (∏ i : Fin n, sg (y (i, false) && y (i, true)) = -1)

def WHIP (x : Vn n → Bool) : Bool := IP (WH x)

theorem sg_WH (x : Vn n → Bool) (p : Pn n) : sg (WH x p) = chi (Kp p) x :=
  sg_decide (chi_pm _ _)

theorem sg_IP (y : Pn n → Bool) : sg (IP y) = ∏ i : Fin n, sg (y (i, false) && y (i, true)) :=
  sg_decide (prod_sg_pm _ _ (fun _ => sg_pm _))

/-! ### degree -/

def KK (P : Finset (Pn n)) : Finset (Vn n) := Finset.univ.filter (fun k => chi P k = -1)

theorem KK_symmDiff (P Q : Finset (Pn n)) : symmDiff (KK P) (KK Q) = KK (symmDiff P Q) := by
  ext k
  simp only [KK, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← chi_mul]
  rcases chi_pm P k with h1 | h1 <;> rcases chi_pm Q k with h2 | h2 <;> rw [h1, h2] <;> norm_num

theorem Kp_eq (p : Pn n) : Kp p = KK {p} := by
  ext k; simp only [Kp, KK, Finset.mem_filter, Finset.mem_univ, true_and, chi,
    Finset.prod_singleton]
  cases k p <;> norm_num [sg]

theorem KK_card (P : Finset (Pn n)) : (KK P).card ≤ 2 ^ (2 * n) / 2 := by
  by_cases hP : P = ∅
  · subst hP
    have : KK (∅ : Finset (Pn n)) = ∅ := by
      ext k; norm_num [KK, chi_empty]
    rw [this]; simp
  · have hs := sum_chi (ι := Pn n) P
    rw [if_neg hP] at hs
    have hsplit : ∑ k : Vn n, chi P k
        = ((Fintype.card (Vn n) : ℚ) - (KK P).card) - (KK P).card := by
      have e : ∀ k : Vn n, chi P k = if chi P k = -1 then -1 else 1 := by
        intro k; rcases chi_pm P k with h | h <;> simp [h]
      rw [Finset.sum_congr rfl (fun k _ => e k), Finset.sum_ite]
      simp only [Finset.sum_const, smul_neg, nsmul_eq_mul, mul_one]
      have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Vn n)))
        (fun k => chi P k = -1)
      rw [Finset.card_univ] at hc
      simp only [KK]
      have : ((Finset.univ.filter (fun k : Vn n => ¬ chi P k = -1)).card : ℚ)
          = (Fintype.card (Vn n) : ℚ) - (Finset.univ.filter (fun k : Vn n => chi P k = -1)).card := by
        rw [← hc]; push_cast; ring
      rw [this]; ring
    rw [hsplit, card_Vn] at hs
    push_cast at hs
    have h2 : ((KK P).card : ℚ) * 2 = 2 ^ (2 * n) := by linarith
    have h3 : (KK P).card * 2 = 2 ^ (2 * n) := by exact_mod_cast h2
    omega

/-- the span of the characters `χ_{K_P}`, closed under products -/
def AK : Submodule ℚ ((Vn n → Bool) → ℚ) :=
  Submodule.span ℚ {F | ∃ P : Finset (Pn n), F = chi (KK P)}

theorem AK_gen (P : Finset (Pn n)) : chi (KK P) ∈ AK (n := n) := Submodule.subset_span ⟨P, rfl⟩

theorem AK_mul {F G : (Vn n → Bool) → ℚ} (hF : F ∈ AK (n := n)) (hG : G ∈ AK (n := n)) :
    F * G ∈ AK (n := n) := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨P, rfl⟩ := hF
    induction hG using Submodule.span_induction with
    | mem G hG =>
      obtain ⟨Q, rfl⟩ := hG
      have : chi (KK P) * chi (KK Q) = chi (KK (symmDiff P Q)) := by
        funext x; rw [Pi.mul_apply, chi_mul, KK_symmDiff]
      rw [this]; exact AK_gen _
    | zero => simp
    | add G1 G2 _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
    | smul c G _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
  | zero => simp
  | add F1 F2 _ _ h1 h2 => rw [add_mul]; exact Submodule.add_mem _ h1 h2
  | smul c F _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

theorem AK_one : (fun _ => (1 : ℚ)) ∈ AK (n := n) := by
  have : chi (KK (∅ : Finset (Pn n))) = fun _ => 1 := by
    funext x
    have : KK (∅ : Finset (Pn n)) = ∅ := by ext k; norm_num [KK, chi_empty]
    rw [this, chi_empty]
  rw [← this]; exact AK_gen _

theorem AK_le : AK (n := n) ≤ LowDeg (ι := Vn n) (2 ^ (2 * n) / 2) := by
  apply Submodule.span_le.mpr
  rintro F ⟨P, rfl⟩
  exact chi_mem _ (KK_card P)

theorem WHIP_lowDeg : (fun x => sg (WHIP (n := n) x)) ∈ LowDeg (ι := Vn n) (2 ^ (2 * n) / 2) := by
  apply AK_le
  have e : (fun x => sg (WHIP (n := n) x)) = ∏ i : Fin n,
      ((1 / 2 : ℚ) • ((fun _ => (1 : ℚ)) + chi (KK {(i, false)}) + chi (KK {(i, true)})
        - chi (KK {(i, false)}) * chi (KK {(i, true)}))) := by
    funext x
    simp only [WHIP, sg_IP, Finset.prod_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
      Pi.mul_apply, smul_eq_mul]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [sg_and, sg_WH, sg_WH, Kp_eq, Kp_eq]; ring
  rw [e]
  have hprod : ∀ T : Finset (Fin n), ∏ i ∈ T,
      ((1 / 2 : ℚ) • ((fun _ => (1 : ℚ)) + chi (KK {(i, false)}) + chi (KK {(i, true)})
        - chi (KK {(i, false)}) * chi (KK {(i, true)}))) ∈ AK (n := n) := by
    intro T
    induction T using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact AK_one
    | insert a T ha ih =>
      rw [Finset.prod_insert ha]
      refine AK_mul (Submodule.smul_mem _ _ ?_) ih
      refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ AK_one (AK_gen _))
        (AK_gen _)) (AK_mul (AK_gen _) (AK_gen _))
  exact hprod _

end WHIP


/-! ### minimal restriction size of `WHIP_n` (Tal, Lemmas 4.4–4.6, Theorem 4.2) -/

section WHIPmr

variable {n : ℕ}

def xorv (u v : Vn n) : Vn n := fun p => xor (u p) (v p)

/-- `(-1)^{⟨u, y⟩}` -/
def D (u y : Vn n) : ℚ := ∏ p, sg (u p && y p)

theorem D_pm (u y : Vn n) : D u y = 1 ∨ D u y = -1 := prod_sg_pm _ _ (fun _ => sg_pm _)

theorem D_comm (u y : Vn n) : D u y = D y u := by
  unfold D; exact Finset.prod_congr rfl (fun p _ => by rw [Bool.and_comm])

theorem D_xor_left (u u' y : Vn n) : D (xorv u u') y = D u y * D u' y := by
  unfold D xorv; rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun p _ => by cases u p <;> cases u' p <;> cases y p <;> simp [sg])

theorem D_xor_right (u y y' : Vn n) : D u (xorv y y') = D u y * D u y' := by
  rw [D_comm, D_xor_left, D_comm y, D_comm y']

theorem D_eq_chi (u y : Vn n) : D u y = chi (Finset.univ.filter (fun p => u p = true)) y := by
  unfold D chi
  rw [Finset.prod_filter]
  exact Finset.prod_congr rfl (fun p _ => by cases u p <;> simp [sg])

def Jv (u : Vn n) : Vn n := fun p => u (p.1, !p.2)

theorem Jv_xor (u v : Vn n) : Jv (xorv u v) = xorv (Jv u) (Jv v) := rfl

theorem Jv_inj : Function.Injective (Jv (n := n)) := by
  intro u v h; funext p
  have := congrFun h (p.1, !p.2); simpa [Jv] using this

/-- the symplectic form, as a sign -/
def Bf (k l : Vn n) : ℚ := D k (Jv l)

theorem Bf_split (k l : Vn n) :
    Bf k l = ∏ i : Fin n, sg (xor (k (i, false) && l (i, true)) (k (i, true) && l (i, false))) := by
  unfold Bf D Jv
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Fintype.prod_bool, sg_xor]; simp; ring

theorem Bf_self (k : Vn n) : Bf k k = 1 := by
  rw [Bf_split]; refine Finset.prod_eq_one (fun i _ => ?_)
  cases k (i, false) <;> cases k (i, true) <;> simp [sg]

/-- flipping coordinate `k` -/
def flip (k : Vn n) (x : Vn n → Bool) : Vn n → Bool := Function.update x k (!x k)

theorem chi_flip (S : Finset (Vn n)) (k : Vn n) (x : Vn n → Bool) :
    chi S (flip k x) = chi S x * (if k ∈ S then -1 else 1) := by
  unfold chi
  by_cases hk : k ∈ S
  · rw [← Finset.mul_prod_erase S _ hk, ← Finset.mul_prod_erase S (fun j => sg (x j)) hk, if_pos hk]
    have : ∏ j ∈ S.erase k, sg (flip k x j) = ∏ j ∈ S.erase k, sg (x j) :=
      Finset.prod_congr rfl (fun j hj => by
        rw [flip, Function.update_of_ne (Finset.ne_of_mem_erase hj)])
    rw [this]
    simp only [flip, Function.update_self]
    cases x k <;> simp [sg] <;> ring
  · rw [if_neg hk, mul_one]
    exact Finset.prod_congr rfl (fun j hj => by
      rw [flip, Function.update_of_ne (show j ≠ k from fun h => hk (h ▸ hj))])

theorem sg_WH_flip (k : Vn n) (x : Vn n → Bool) (p : Pn n) :
    sg (WH (flip k x) p) = sg (WH x p) * sg (k p) := by
  rw [sg_WH, sg_WH, chi_flip]
  congr 1
  simp only [Kp, Finset.mem_filter, Finset.mem_univ, true_and]
  cases k p <;> simp [sg]

theorem four_point (a b k0 k1 l0 l1 : Bool) :
    sg (a && b) * sg (xor a k0 && xor b k1) * sg (xor a l0 && xor b l1)
      * sg (xor (xor a k0) l0 && xor (xor b k1) l1)
      = sg (xor (k0 && l1) (k1 && l0)) := by
  cases a <;> cases b <;> cases k0 <;> cases k1 <;> cases l0 <;> cases l1 <;> norm_num [sg]

theorem sg_WHIP (x : Vn n → Bool) :
    sg (WHIP x) = ∏ i : Fin n, sg (WH x (i, false) && WH x (i, true)) := sg_IP _

theorem WH_flip (k : Vn n) (x : Vn n → Bool) (p : Pn n) :
    WH (flip k x) p = xor (WH x p) (k p) := by
  apply sg_inj; rw [sg_WH_flip, sg_xor]

theorem flip_comm (k l : Vn n) (x : Vn n → Bool) (h : k ≠ l) :
    flip k (flip l x) = flip l (flip k x) := by
  funext j
  by_cases hk : j = k
  · subst hk; simp [flip, Function.update_of_ne h]
  · by_cases hl : j = l
    · subst hl; simp [flip, Function.update_of_ne (Ne.symm h)]
    · simp [flip, Function.update_of_ne hk, Function.update_of_ne hl]

/-- second difference of `WHIP` along two coordinates is the symplectic form -/
theorem WHIP_second_diff (k l : Vn n) (x : Vn n → Bool) :
    sg (WHIP x) * sg (WHIP (flip k x)) * sg (WHIP (flip l x)) * sg (WHIP (flip k (flip l x)))
      = Bf k l := by
  rw [sg_WHIP, sg_WHIP, sg_WHIP, sg_WHIP, Bf_split, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp only [WH_flip]
  have := four_point (WH x (i, false)) (WH x (i, true)) (k (i, false)) (k (i, true))
    (l (i, false)) (l (i, true))
  rw [← this]
  have e1 : xor (xor (WH x (i, false)) (l (i, false))) (k (i, false))
      = xor (xor (WH x (i, false)) (k (i, false))) (l (i, false)) := by
    cases WH x (i, false) <;> cases k (i, false) <;> cases l (i, false) <;> rfl
  have e2 : xor (xor (WH x (i, true)) (l (i, true))) (k (i, true))
      = xor (xor (WH x (i, true)) (k (i, true))) (l (i, true)) := by
    cases WH x (i, true) <;> cases k (i, true) <;> cases l (i, true) <;> rfl
  rw [e1, e2]

/-- xor-sums of a set of vectors -/
def xs (T : Finset (Vn n)) : Vn n := fun p => decide (chi T (fun k => k p) = -1)

theorem sg_xs (T : Finset (Vn n)) (p : Pn n) : sg (xs T p) = chi T (fun k => k p) :=
  sg_decide (chi_pm _ _)

theorem xs_symmDiff (T1 T2 : Finset (Vn n)) : xs (symmDiff T1 T2) = xorv (xs T1) (xs T2) := by
  funext p; apply sg_inj
  rw [sg_xs, xorv, sg_xor, sg_xs, sg_xs, chi_mul]

theorem xs_empty : xs (∅ : Finset (Vn n)) = fun _ => false := by
  funext p; apply sg_inj; rw [sg_xs, chi_empty]; rfl

theorem xs_single (k : Vn n) : xs {k} = k := by
  funext p; apply sg_inj; rw [sg_xs]; simp [chi]

theorem D_xs_left (T : Finset (Vn n)) (y : Vn n) : D (xs T) y = ∏ k ∈ T, D k y := by
  induction T using Finset.induction_on with
  | empty =>
    rw [xs_empty, Finset.prod_empty]; unfold D; simp [sg]
  | insert k T hk ih =>
    have : insert k T = symmDiff {k} T := by
      ext j; simp only [Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton]
      constructor
      · rintro (rfl | h)
        · exact Or.inl ⟨rfl, hk⟩
        · by_cases hj : j = k
          · subst hj; exact absurd h hk
          · exact Or.inr ⟨h, hj⟩
      · rintro (⟨rfl, _⟩ | ⟨h, _⟩)
        · exact Or.inl rfl
        · exact Or.inr h
    rw [this, xs_symmDiff, D_xor_left, xs_single, ← this, Finset.prod_insert hk, ih]

theorem Bf_xs (T1 T2 : Finset (Vn n)) :
    Bf (xs T1) (xs T2) = ∏ k ∈ T1, ∏ l ∈ T2, Bf k l := by
  unfold Bf
  rw [D_xs_left]
  refine Finset.prod_congr rfl (fun k _ => ?_)
  rw [D_comm]
  have : Jv (xs T2) = xs (T2.image Jv) := by
    funext p; apply sg_inj
    rw [sg_xs]; simp only [Jv]; rw [sg_xs]
    unfold chi; rw [Finset.prod_image (fun a _ b _ h => Jv_inj h)]; rfl
  rw [this, D_xs_left, Finset.prod_image (fun a _ b _ h => Jv_inj h)]
  exact Finset.prod_congr rfl (fun l _ => D_comm _ _)

/-- an isotropic set of vectors has at most `2^n` elements -/
theorem isotropic_card (S : Finset (Vn n)) (hS : ∀ k ∈ S, ∀ l ∈ S, Bf k l = 1) :
    S.card ≤ 2 ^ n := by
  classical
  set W := S.powerset.image xs with hW
  have hWxor : ∀ u ∈ W, ∀ v ∈ W, xorv u v ∈ W := by
    intro u hu v hv
    simp only [hW, Finset.mem_image, Finset.mem_powerset] at hu hv ⊢
    obtain ⟨T1, h1, rfl⟩ := hu; obtain ⟨T2, h2, rfl⟩ := hv
    refine ⟨symmDiff T1 T2, ?_, xs_symmDiff _ _⟩
    intro j hj; rw [Finset.mem_symmDiff] at hj
    rcases hj with ⟨h, _⟩ | ⟨h, _⟩
    · exact h1 h
    · exact h2 h
  have hW0 : (fun _ => false : Vn n) ∈ W := by
    simp only [hW, Finset.mem_image, Finset.mem_powerset]
    exact ⟨∅, Finset.empty_subset _, xs_empty⟩
  have hSW : S.card ≤ W.card := by
    have : S.image (fun k => xs {k}) ⊆ W := by
      intro u hu
      simp only [Finset.mem_image] at hu
      obtain ⟨k, hk, rfl⟩ := hu
      simp only [hW, Finset.mem_image, Finset.mem_powerset]
      exact ⟨{k}, Finset.singleton_subset_iff.mpr hk, rfl⟩
    have h2 := Finset.card_le_card this
    rwa [Finset.card_image_of_injective _ (fun a b h => by simpa [xs_single] using h)] at h2
  have hiso : ∀ u ∈ W, ∀ v ∈ W, Bf u v = 1 := by
    intro u hu v hv
    simp only [hW, Finset.mem_image, Finset.mem_powerset] at hu hv
    obtain ⟨T1, h1, rfl⟩ := hu; obtain ⟨T2, h2, rfl⟩ := hv
    rw [Bf_xs]
    exact Finset.prod_eq_one (fun k hk => Finset.prod_eq_one (fun l hl => hS k (h1 hk) l (h2 hl)))
  set perp := Finset.univ.filter (fun y : Vn n => ∀ u ∈ W, D u y = 1) with hperp
  -- |W| · |W^⊥| = 2^{2n}
  have hcount : (W.card : ℚ) * perp.card = 2 ^ (2 * n) := by
    have hinner : ∀ y : Vn n, ∑ u ∈ W, D u y = if y ∈ perp then (W.card : ℚ) else 0 := by
      intro y
      split_ifs with hy
      · simp only [hperp, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        rw [Finset.sum_congr rfl (fun u hu => hy u hu)]; simp
      · simp only [hperp, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        push Not at hy
        obtain ⟨u0, hu0, hne⟩ := hy
        have hm : D u0 y = -1 := (D_pm u0 y).resolve_left hne
        have hflip : ∑ u ∈ W, D u y = ∑ u ∈ W, D (xorv u u0) y := by
          apply Finset.sum_nbij' (fun u => xorv u u0) (fun u => xorv u u0)
          · intro u hu; exact hWxor u hu u0 hu0
          · intro u hu; exact hWxor u hu u0 hu0
          · intro u _; funext p; simp [xorv]
          · intro u _; funext p; simp [xorv]
          · intro u _; congr 1; funext p; simp [xorv]
        have : ∑ u ∈ W, D (xorv u u0) y = - ∑ u ∈ W, D u y := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl (fun u _ => by rw [D_xor_left, hm]; ring)
        linarith
    have htot : ∑ y : Vn n, ∑ u ∈ W, D u y = 2 ^ (2 * n) := by
      rw [Finset.sum_comm]
      have : ∀ u : Vn n, ∑ y : Vn n, D u y = if u = (fun _ => false) then 2 ^ (2 * n) else 0 := by
        intro u
        simp_rw [D_eq_chi]
        rw [sum_chi]
        have hc : Fintype.card (Pn n) = 2 * n := by simp [mul_comm]
        rw [hc]
        congr 1
        apply propext
        constructor
        · intro h; funext p
          by_contra hp
          have : p ∈ Finset.univ.filter (fun p => u p = true) := by simpa using hp
          rw [h] at this; simp at this
        · intro h; subst h; simp
      rw [Finset.sum_congr rfl (fun u _ => this u), Finset.sum_ite_eq' W, if_pos hW0]
    rw [Finset.sum_congr rfl (fun y _ => hinner y), Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, nsmul_eq_mul] at htot
    have : (Finset.univ.filter (fun y => y ∈ perp)) = perp := by ext y; simp
    rw [this] at htot
    linarith
  have hJ : W.image Jv ⊆ perp := by
    intro y hy
    simp only [Finset.mem_image] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    simp only [hperp, Finset.mem_filter, Finset.mem_univ, true_and]
    intro u hu; exact hiso u hu v hv
  have hWp : W.card ≤ perp.card := by
    have := Finset.card_le_card hJ
    rwa [Finset.card_image_of_injective _ Jv_inj] at this
  have hsq : W.card * W.card ≤ 2 ^ n * 2 ^ n := by
    have h1 : W.card * perp.card = 2 ^ (2 * n) := by exact_mod_cast hcount
    have h2 : W.card * W.card ≤ W.card * perp.card := Nat.mul_le_mul_left _ hWp
    rw [h1, show 2 * n = n + n by ring, pow_add] at h2; exact h2
  have hWn : W.card ≤ 2 ^ n := by
    by_contra h; push Not at h
    have := Nat.mul_lt_mul'' h h
    omega
  omega

theorem agree_flip {F : Finset (Vn n)} {a x : Vn n → Bool} (k : Vn n) (hk : k ∉ F)
    (hx : Agree F a x) : Agree F a (flip k x) := by
  intro j hj
  have : j ≠ k := fun h => hk (h ▸ hj)
  simp [flip, Function.update_of_ne this, hx j hj]

/-- Tal, Theorem 4.2 (lower bound): `mr(WHIP_n) ≥ 2^{2n} - 2^n`. -/
theorem WHIP_mr : MrGe (WHIP (n := n)) (2 ^ (2 * n) - 2 ^ n) := by
  intro F a hF ⟨w, c, hw⟩
  set S := Finset.univ \ F with hS
  have hScard : 2 ^ n < S.card := by
    rw [hS, Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_univ, card_Vn]
    omega
  have hiso : ∀ k ∈ S, ∀ l ∈ S, Bf k l = 1 := by
    intro k hk l hl
    by_cases hkl : k = l
    · subst hkl; exact Bf_self k
    have hkF : k ∉ F := by simp [hS] at hk; exact hk
    have hlF : l ∉ F := by simp [hS] at hl; exact hl
    have a0 : Agree F a a := agree_self F a
    have ak := agree_flip k hkF a0
    have al := agree_flip l hlF a0
    have akl := agree_flip k hkF al
    rw [← WHIP_second_diff k l a, hw a a0, hw _ ak, hw _ al, hw _ akl, chi_flip, chi_flip,
      chi_flip, chi_flip]
    have e : (sg c * chi w a) ^ 2 = 1 := by rw [mul_pow, sq, sq, sg_sq, chi_sq, one_mul]
    by_cases h1 : k ∈ w <;> by_cases h2 : l ∈ w <;> simp only [h1, h2, if_true, if_false] <;>
      linear_combination ((sg c * chi w a) ^ 2 + 1) * e
  have := isotropic_card S hiso
  omega

end WHIPmr


/-! ## Powers, transport to `Fin N`, and Theorem 1 -/

theorem power_exists (n m : ℕ) (hm : 1 ≤ m) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (f : (ι → Bool) → Bool),
      Fintype.card ι = (2 ^ (2 * n)) ^ m ∧
      (fun x => sg (f x)) ∈ LowDeg (ι := ι) ((2 ^ (2 * n) / 2) ^ m) ∧
      MrGe f ((2 ^ (2 * n) - 2 ^ n) ^ m) := by
  induction m, hm using Nat.le_induction with
  | base =>
    exact ⟨Vn n, inferInstance, inferInstance, WHIP, by rw [card_Vn, pow_one],
      by rw [pow_one]; exact WHIP_lowDeg, by rw [pow_one]; exact WHIP_mr⟩
  | succ m hm ih =>
    obtain ⟨ι, _, _, f, hc, hd, hr⟩ := ih
    refine ⟨Vn n × ι, inferInstance, inferInstance, comp WHIP f, ?_, ?_, ?_⟩
    · rw [Fintype.card_prod, card_Vn, hc, pow_succ']
    · rw [pow_succ']; exact comp_lowDeg WHIP f WHIP_lowDeg hd
    · rw [pow_succ']; exact comp_mr WHIP_mr hr

theorem transport {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (e : ι ≃ Fin N)
    (f : (ι → Bool) → Bool) {d r : ℕ} (hd : (fun x => sg (f x)) ∈ LowDeg (ι := ι) d)
    (hr : MrGe f r) :
    (∀ S : Finset (Fin N), d < S.card →
      ∑ x : Fin N → Bool, chi S x * sg (f (x ∘ e)) = 0) ∧
    MrGe (fun x : Fin N → Bool => f (x ∘ e)) r := by
  have hchi : ∀ (S : Finset (Fin N)) (y : ι → Bool),
      chi S (y ∘ e.symm) = chi (S.map e.symm.toEmbedding) y := by
    intro S y; unfold chi; rw [Finset.prod_map]; rfl
  constructor
  · intro S hS
    let φ : (Fin N → Bool) ≃ (ι → Bool) :=
      { toFun := fun x => x ∘ e, invFun := fun y => y ∘ e.symm,
        left_inv := fun x => by funext i; simp,
        right_inv := fun y => by funext j; simp }
    rw [← Fintype.sum_equiv φ.symm (fun y => chi S (y ∘ e.symm) * sg (f y))
      (fun x => chi S x * sg (f (x ∘ e))) (fun y => by
        simp only [φ, Equiv.coe_fn_symm_mk]
        congr 3; funext j; simp)]
    simp_rw [hchi]
    exact coef_vanish hd _ (by simpa using hS)
  · intro F a hF ⟨w, c, hw⟩
    apply hr (F.map e.symm.toEmbedding) (a ∘ e) (by simpa using hF)
    refine ⟨w.map e.symm.toEmbedding, c, fun y hy => ?_⟩
    have hy' : Agree F a (y ∘ e.symm) := by
      intro i hi
      have := hy (e.symm i) (Finset.mem_map_of_mem _ hi)
      simpa using this
    have := hw (y ∘ e.symm) hy'
    rw [← hchi]
    have e1 : (y ∘ e.symm) ∘ e = y := by funext j; simp
    simp only at this
    rw [e1] at this; exact this

theorem sg_par {N : ℕ} (w : Finset (Fin N)) (x : Fin N → Bool) :
    sg (decide (Odd (w.filter (fun i => x i = true)).card)) = chi w x := by
  unfold chi
  have : ∏ i ∈ w, sg (x i) = ∏ i ∈ w, (if x i = true then (-1 : ℚ) else 1) :=
    Finset.prod_congr rfl (fun i _ => by cases x i <;> rfl)
  rw [this, Finset.prod_ite]
  simp only [Finset.prod_const, one_pow, mul_one]
  rcases Nat.even_or_odd (w.filter (fun i => x i = true)).card with h | h
  · rw [h.neg_one_pow, decide_eq_false (Nat.not_odd_iff_even.mpr h)]; rfl
  · rw [h.neg_one_pow, decide_eq_true h]; rfl

theorem int_sum_cast {N : ℕ} (S : Finset (Fin N)) (f : (Fin N → Bool) → Bool) :
    ((∑ x : Fin N → Bool, (∏ i ∈ S, if x i then (-1 : ℤ) else 1) * (if f x then -1 else 1) : ℤ) : ℚ)
      = ∑ x : Fin N → Bool, chi S x * sg (f x) := by
  push_cast
  refine Finset.sum_congr rfl (fun x _ => ?_)
  unfold chi sg
  congr 1


theorem theorem_1 (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ ∃ f : (Fin N → Bool) → Bool,
      (∀ S : Finset (Fin N), ε * N < S.card →
        ∑ x : Fin N → Bool, (∏ i ∈ S, if x i then (-1 : ℤ) else 1) * (if f x then -1 else 1) = 0) ∧
      (∀ (F : Finset (Fin N)) (a : Fin N → Bool), (F.card : ℝ) < (1 - δ) * N →
        ¬ ∃ (w : Finset (Fin N)) (c : Bool), ∀ x : Fin N → Bool, (∀ i ∈ F, x i = a i) →
          f x = xor c (decide (Odd (w.filter (fun i => x i = true)).card))) := by
  -- parameters
  obtain ⟨m0, hm0⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  set m := m0 + 1 with hmdef
  have hm1 : 1 ≤ m := by omega
  have hmε : (1 / 2 : ℝ) ^ m < ε := by
    calc (1 / 2 : ℝ) ^ m = (1 / 2) ^ m0 * (1 / 2) := by rw [hmdef, pow_succ]
      _ ≤ (1 / 2) ^ m0 := by
          have : (0 : ℝ) ≤ (1 / 2) ^ m0 := by positivity
          nlinarith
      _ < ε := hm0
  obtain ⟨n1, hn1⟩ := pow_unbounded_of_one_lt ((m : ℝ) / δ) (by norm_num : (1 : ℝ) < 2)
  set n := n1 + N₀ + 1 with hndef
  have hn1' : (m : ℝ) / δ < 2 ^ n := by
    calc (m : ℝ) / δ < 2 ^ n1 := hn1
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨ι, _, _, f, hc, hd, hr⟩ := power_exists n m hm1
  set N := Fintype.card ι with hN
  obtain ⟨T1, T2⟩ := transport (Fintype.equivFin ι) f hd hr
  have hpow : 2 ^ n ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hNbig : N₀ ≤ N := by
    rw [hc]
    calc N₀ ≤ n := by omega
      _ ≤ 2 ^ n := (Nat.lt_two_pow_self).le
      _ ≤ 2 ^ (2 * n) := hpow
      _ ≤ (2 ^ (2 * n)) ^ m := Nat.le_self_pow (by omega) _
  refine ⟨N, hNbig, fun x => f (x ∘ Fintype.equivFin ι), ?_, ?_⟩
  · -- degree
    intro S hS
    have hNpos : (0 : ℝ) < N := by
      rw [hc]; push_cast; positivity
    have hhalf : 2 ^ (2 * n) / 2 * 2 = 2 ^ (2 * n) := by
      have : 2 * n = (2 * n - 1) + 1 := by omega
      rw [this, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    have hdN : (((2 ^ (2 * n) / 2) ^ m : ℕ) : ℝ) = N * (1 / 2) ^ m := by
      rw [hc]
      have : ((2 ^ (2 * n) / 2 : ℕ) : ℝ) = (2 : ℝ) ^ (2 * n) / 2 := by
        rw [eq_div_iff (by norm_num)]; exact_mod_cast hhalf
      push_cast [this]
      rw [div_pow, one_div_pow]; ring
    have hlt : ((2 ^ (2 * n) / 2) ^ m : ℕ) < S.card := by
      have : (((2 ^ (2 * n) / 2) ^ m : ℕ) : ℝ) < S.card := by
        rw [hdN]
        calc (N : ℝ) * (1 / 2) ^ m < N * ε := by exact mul_lt_mul_of_pos_left hmε hNpos
          _ = ε * N := by ring
          _ < S.card := hS
      exact_mod_cast this
    have := T1 S hlt
    have h2 := int_sum_cast S (fun x => f (x ∘ Fintype.equivFin ι))
    rw [this] at h2
    exact_mod_cast h2
  · -- minimal restriction size
    intro F a hF ⟨w, c, hw⟩
    have hrN : (1 - δ) * N ≤ (((2 ^ (2 * n) - 2 ^ n) ^ m : ℕ) : ℝ) := by
      rw [hc]
      push_cast [Nat.cast_sub hpow]
      have hq : (0 : ℝ) < 2 ^ n := by positivity
      have e1 : ((2 : ℝ) ^ (2 * n) - 2 ^ n) = 2 ^ (2 * n) * (1 + (-(1 / 2 ^ n))) := by
        rw [show 2 * n = n + n by ring, pow_add]; field_simp; ring
      rw [e1, mul_pow]
      have hb := one_add_mul_le_pow (a := -(1 / (2 : ℝ) ^ n)) (by
        have : (1 / (2 : ℝ) ^ n) ≤ 1 := by rw [div_le_one hq]; exact one_le_pow₀ (by norm_num)
        linarith) m
      have hmd : (m : ℝ) * (1 / 2 ^ n) < δ := by
        rw [div_lt_iff₀ hδ] at hn1'
        rw [mul_one_div, div_lt_iff₀ hq]; linarith
      have hP : (0 : ℝ) ≤ ((2 : ℝ) ^ (2 * n)) ^ m := by positivity
      nlinarith
    have hFlt : F.card < (2 ^ (2 * n) - 2 ^ n) ^ m := by
      have : (F.card : ℝ) < (((2 ^ (2 * n) - 2 ^ n) ^ m : ℕ) : ℝ) := lt_of_lt_of_le hF hrN
      exact_mod_cast this
    apply T2 F a hFlt
    refine ⟨w, c, fun x hx => ?_⟩
    rw [hw x hx, sg_xor, sg_par]

theorem kalai_question_negative :
    ¬ ∀ (n : ℕ) (g : (Fin n → Bool) → Bool),
      (∀ S : Finset (Fin n), n < 3 * S.card →
        ∑ x : Fin n → Bool, (∏ i ∈ S, if x i then (-1 : ℤ) else 1) * (if g x then -1 else 1) = 0) →
      ∃ (F : Finset (Fin n)) (a : Fin n → Bool), 3 * F.card ≤ 2 * n ∧
        ∃ (w : Finset (Fin n)) (c : Bool), ∀ x : Fin n → Bool, (∀ i ∈ F, x i = a i) →
          g x = xor c (decide (Odd (w.filter (fun i => x i = true)).card)) := by
  intro H
  obtain ⟨N, hN1, f, hdeg, hmr⟩ := theorem_1 (3 / 10) (3 / 10) (by norm_num) (by norm_num) 1
  obtain ⟨F, a, hF, haff⟩ := H N f (fun S hS => hdeg S (by
    have : (N : ℝ) < 3 * S.card := by exact_mod_cast hS
    have h0 : (0 : ℝ) ≤ N := by positivity
    linarith))
  apply hmr F a _ haff
  have h1 : (3 : ℝ) * F.card ≤ 2 * N := by exact_mod_cast hF
  have h2 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  linarith


end TalK

theorem solution (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ ∃ f : (Fin N → Bool) → Bool,
      (∀ S : Finset (Fin N), ε * N < S.card →
        ∑ x : Fin N → Bool, (∏ i ∈ S, if x i then (-1 : ℤ) else 1) * (if f x then -1 else 1) = 0) ∧
      (∀ (F : Finset (Fin N)) (a : Fin N → Bool), (F.card : ℝ) < (1 - δ) * N →
        ¬ ∃ (w : Finset (Fin N)) (c : Bool), ∀ x : Fin N → Bool, (∀ i ∈ F, x i = a i) →
          f x = xor c (decide (Odd (w.filter (fun i => x i = true)).card))) :=
  TalK.theorem_1 ε δ hε hδ N₀
