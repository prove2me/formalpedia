-- Prove2me | solution 1 for DecCosetMoE.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:36:18.767841+00:00
-- url     : https://prove2.me/submissions/bf54c23b-d911-40b9-96c5-693e14f6724c

import Mathlib
import Definitions.hex_31.hex_b4.Def_DecCosetMoE_CP
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

open DecCosetMoE
open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

namespace L8

variable {G : GateSet}

/-- Selective partial traces are completely positive: Kraus form. -/
theorem kraus_psd {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
    (R : α → β → Prop) [∀ a b, Decidable (R a b)] (g : α → γ) (ρ : Matrix α α ℂ)
    (hρ : ρ.PosSemidef) :
    (Matrix.of fun b b' => ∑ a, ∑ a', if R a b ∧ R a' b' ∧ g a = g a' then ρ a a' else 0).PosSemidef := by
  set K : γ → Matrix β α ℂ := fun c => Matrix.of fun b a => if R a b ∧ g a = c then (1:ℂ) else 0
    with hK
  have e1 : ∀ (b b' : β) (a a' : α), (if R a b ∧ R a' b' ∧ g a = g a' then ρ a a' else 0) =
      ∑ c, (if R a b ∧ g a = c then (1:ℂ) else 0) * ρ a a' *
        star (if R a' b' ∧ g a' = c then (1:ℂ) else 0) := by
    intro b b' a a'
    by_cases h1 : R a b <;> by_cases h2 : R a' b' <;> simp only [h1, h2, true_and, false_and,
      if_false, zero_mul, mul_zero, star_zero, Finset.sum_const_zero, and_false]
    by_cases h3 : g a = g a'
    · rw [if_pos h3, h3]
      rw [Finset.sum_eq_single (g a')]
      · simp
      · intro c _ hc; simp [Ne.symm hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg h3]
      symm
      refine Finset.sum_eq_zero (fun c _ => ?_)
      by_cases hc : g a = c
      · have hc' : ¬ g a' = c := fun h => h3 (hc.trans h.symm)
        simp [hc, hc']
      · simp [hc]
  have hM : (Matrix.of fun b b' => ∑ a, ∑ a', if R a b ∧ R a' b' ∧ g a = g a' then ρ a a' else 0) =
      ∑ c, K c * ρ * (K c)ᴴ := by
    ext b b'
    rw [Matrix.sum_apply]
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hK, Finset.sum_mul]
    simp_rw [e1 b b']
    conv_rhs => rw [Finset.sum_comm]; enter [2, a']; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hM]
  exact Matrix.posSemidef_sum _ (fun c _ => hρ.mul_mul_conjTranspose_same (K c))

/-! ### `fit` -/

/-- Selector of `fit`. -/
def fitR {n m : ℕ} (a : DecCosetMoE.Bits n) (b : DecCosetMoE.Bits m) : Prop :=
  (∀ i : Fin n, ∀ j : Fin m, i.val = j.val → a i = b j) ∧ (∀ j : Fin m, n ≤ j.val → b j = false)

/-- Surplus part of `fit`. -/
def fitG (m : ℕ) {n : ℕ} (a : DecCosetMoE.Bits n) : DecCosetMoE.Bits n := fun i => if m ≤ i.val then a i else false

open Classical in
theorem fit_eq_kraus {n m : ℕ} (ρ : Matrix (DecCosetMoE.Bits n) (DecCosetMoE.Bits n) ℂ) :
    (fit ρ : Matrix (DecCosetMoE.Bits m) (DecCosetMoE.Bits m) ℂ) = Matrix.of fun b b' => ∑ a, ∑ a',
      if fitR a b ∧ fitR a' b' ∧ fitG m a = fitG m a' then ρ a a' else 0 := by
  ext b b'
  simp only [fit, Matrix.of_apply]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ => if_congr ?_ rfl rfl))
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨fun i j hij => (h1 i j hij).1, fun j hj => (h3 j hj).1⟩,
      ⟨fun i j hij => (h1 i j hij).2, fun j hj => (h3 j hj).2⟩, ?_⟩
    funext i
    simp only [fitG]
    split_ifs with hi
    · exact h2 i hi
    · rfl
  · rintro ⟨⟨h1, h3⟩, ⟨h1', h3'⟩, hg⟩
    refine ⟨fun i j hij => ⟨h1 i j hij, h1' i j hij⟩, fun i hi => ?_, fun j hj => ⟨h3 j hj, h3' j hj⟩⟩
    have := congrFun hg i
    simp only [fitG, if_pos hi] at this
    exact this

open Classical in
theorem fit_psd {n m : ℕ} (ρ : Matrix (DecCosetMoE.Bits n) (DecCosetMoE.Bits n) ℂ) (hρ : ρ.PosSemidef) :
    (fit ρ : Matrix (DecCosetMoE.Bits m) (DecCosetMoE.Bits m) ℂ).PosSemidef := by
  rw [fit_eq_kraus]
  exact kraus_psd (fun a b => fitR a b) (fitG m) ρ hρ

/-- The fitted basis string. -/
def fitF (m : ℕ) {n : ℕ} (a : DecCosetMoE.Bits n) : DecCosetMoE.Bits m :=
  fun j => if h : j.val < n then a ⟨j.val, h⟩ else false

open Classical in
theorem fit_trace {n m : ℕ} (ρ : Matrix (DecCosetMoE.Bits n) (DecCosetMoE.Bits n) ℂ) :
    (fit ρ : Matrix (DecCosetMoE.Bits m) (DecCosetMoE.Bits m) ℂ).trace = ρ.trace := by
  have key : ∀ (a a' : DecCosetMoE.Bits n) (b : DecCosetMoE.Bits m),
      ((∀ i : Fin n, ∀ j : Fin m, i.val = j.val → a i = b j ∧ a' i = b j) ∧
        (∀ i : Fin n, m ≤ i.val → a i = a' i) ∧
        (∀ j : Fin m, n ≤ j.val → b j = false ∧ b j = false)) ↔ (a' = a ∧ b = fitF m a) := by
    intro a a' b
    constructor
    · rintro ⟨h1, h2, h3⟩
      constructor
      · funext i
        by_cases hi : m ≤ i.val
        · exact (h2 i hi).symm
        · have := h1 i ⟨i.val, by omega⟩ rfl
          exact this.2.trans this.1.symm
      · funext j
        simp only [fitF]
        split_ifs with hj
        · exact (h1 ⟨j.val, hj⟩ j rfl).1.symm
        · exact (h3 j (by omega)).1
    · rintro ⟨rfl, rfl⟩
      refine ⟨fun i j hij => ?_, fun i _ => rfl, fun j hj => ?_⟩
      · have hj : j.val < n := hij ▸ i.isLt
        simp only [fitF, dif_pos hj]
        have : (⟨j.val, hj⟩ : Fin n) = i := Fin.ext hij.symm
        rw [this]; exact ⟨rfl, rfl⟩
      · simp [fitF, show ¬ j.val < n by omega]
  simp only [Matrix.trace, Matrix.diag, fit, Matrix.of_apply]
  have : ∀ b : DecCosetMoE.Bits m, (∑ a : DecCosetMoE.Bits n, ∑ a' : DecCosetMoE.Bits n,
      if ((∀ i : Fin n, ∀ j : Fin m, i.val = j.val → a i = b j ∧ a' i = b j) ∧
        (∀ i : Fin n, m ≤ i.val → a i = a' i) ∧
        (∀ j : Fin m, n ≤ j.val → b j = false ∧ b j = false)) then ρ a a' else 0) =
      ∑ a : DecCosetMoE.Bits n, if b = fitF m a then ρ a a else 0 := by
    intro b
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp_rw [key a _ b]
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'; simp [ha']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl (fun b _ => this b), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_ite_eq']
  simp

/-! ### gates, circuits, channels -/

open Classical in
theorem sum_agree {W a : ℕ} (w : Fin a ↪ Fin W) (y : Fin W → Bool) (F : (Fin a → Bool) → ℂ) :
    (∑ y' : Fin W → Bool, if (∀ c, c ∉ Set.range w → y' c = y c) then F (fun j => y' (w j)) else 0)
      = ∑ s, F s := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun y' => fun j => y' (w j))
    (fun s => fun c => if h : c ∈ Set.range w then s (Classical.choose h) else y c)
    (fun _ _ => Finset.mem_univ _) (fun s _ => ?_) (fun y' hy' => ?_) (fun s _ => ?_)
    (fun _ _ => rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro c hc
    rw [dif_neg hc]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy'
    funext c
    by_cases hc : c ∈ Set.range w
    · rw [dif_pos hc]
      exact congrArg y' (Classical.choose_spec hc)
    · rw [dif_neg hc]; exact (hy' c hc).symm
  · funext j
    have hj : w j ∈ Set.range w := ⟨j, rfl⟩
    simp only [dif_pos hj]
    congr 1
    exact w.injective (Classical.choose_spec hj)

open Classical in
theorem gateMat_unitary {W : ℕ} (g : Σ i : Fin G.k, Fin (G.arity i) ↪ Fin W) :
    star (gateMat g) * gateMat g = 1 := by
  have hU : star (G.mat g.1) * G.mat g.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp (G.mat_unitary g.1)
  ext y y''
  simp only [Matrix.mul_apply, Matrix.star_apply, gateMat, Matrix.of_apply]
  by_cases hyy : ∀ c, c ∉ Set.range g.2 → y c = y'' c
  · have e : ∀ y' : Fin W → Bool, ((∀ c, c ∉ Set.range g.2 → y' c = y'' c) ↔
        (∀ c, c ∉ Set.range g.2 → y' c = y c)) := fun y' =>
      ⟨fun h c hc => (h c hc).trans (hyy c hc).symm, fun h c hc => (h c hc).trans (hyy c hc)⟩
    have : ∀ y' : Fin W → Bool,
        star (if ∀ c, c ∉ Set.range g.2 → y' c = y c then
          G.mat g.1 (fun j => y' (g.2 j)) (fun j => y (g.2 j)) else 0) *
        (if ∀ c, c ∉ Set.range g.2 → y' c = y'' c then
          G.mat g.1 (fun j => y' (g.2 j)) (fun j => y'' (g.2 j)) else 0) =
        if ∀ c, c ∉ Set.range g.2 → y' c = y c then
          star (G.mat g.1 (fun j => y' (g.2 j)) (fun j => y (g.2 j))) *
            G.mat g.1 (fun j => y' (g.2 j)) (fun j => y'' (g.2 j)) else 0 := by
      intro y'
      by_cases h : ∀ c, c ∉ Set.range g.2 → y' c = y c
      · rw [if_pos h, if_pos h, if_pos ((e y').mpr h)]
      · rw [if_neg h, if_neg h, if_neg (fun h' => h ((e y').mp h'))]; simp
    rw [Finset.sum_congr rfl (fun y' _ => this y')]
    rw [sum_agree g.2 y (fun s => star (G.mat g.1 s (fun j => y (g.2 j))) *
      G.mat g.1 s (fun j => y'' (g.2 j)))]
    have h2 := congrFun (congrFun hU (fun j => y (g.2 j))) (fun j => y'' (g.2 j))
    simp only [Matrix.mul_apply, Matrix.star_apply] at h2
    rw [h2, Matrix.one_apply, Matrix.one_apply]
    by_cases h : y = y''
    · subst h; simp
    · rw [if_neg h, if_neg]
      intro h'
      apply h; funext c; by_cases hc : c ∈ Set.range g.2
      · obtain ⟨j, rfl⟩ := hc; exact congrFun h' j
      · exact hyy c hc
  · rw [Matrix.one_apply, if_neg (fun h => hyy (fun c _ => by rw [h]))]
    refine Finset.sum_eq_zero (fun y' _ => ?_)
    by_cases h1 : ∀ c, c ∉ Set.range g.2 → y' c = y c
    · by_cases h2 : ∀ c, c ∉ Set.range g.2 → y' c = y'' c
      · exact absurd (fun c hc => (h1 c hc).symm.trans (h2 c hc)) hyy
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, star_zero, zero_mul]

open Classical in
theorem queryMat_noO {W m : ℕ} (w : Fin (m + 1) ↪ Fin W) : queryMat noO w = 1 := by
  ext y y'
  simp only [queryMat, noO, Bool.xor_false, Matrix.of_apply, Matrix.one_apply]
  by_cases h : y = y'
  · subst h; simp
  · rw [if_neg h, if_neg]
    rintro ⟨h1, h2, h3⟩
    apply h; funext c
    by_cases hc : c ∈ Set.range w
    · obtain ⟨j, rfl⟩ := hc
      cases j using Fin.lastCases with
      | last => exact h3
      | cast j => exact h2 j
    · exact h1 c hc

theorem ogateMat_unitary {W : ℕ} (g : OGate G W) : star (ogateMat noO g) * ogateMat noO g = 1 := by
  cases g with
  | gate g => exact gateMat_unitary g
  | query m w => simp [ogateMat, queryMat_noO]

theorem foldl_unitary {W : ℕ} (l : List (OGate G W)) (U : Matrix (Fin W → Bool) (Fin W → Bool) ℂ)
    (hU : star U * U = 1) :
    star (l.foldl (fun U g => ogateMat noO g * U) U) *
      (l.foldl (fun U g => ogateMat noO g * U) U) = 1 := by
  induction l generalizing U with
  | nil => simpa using hU
  | cons g l ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (star (ogateMat noO g)), ogateMat_unitary,
      Matrix.one_mul, hU]

theorem oCircUnitary_unitary (C : OCirc G) : star (oCircUnitary noO C) * oCircUnitary noO C = 1 :=
  foldl_unitary _ _ (by simp)

open Classical in
theorem oInMat_iso (C : OCirc G) : (oInMat C)ᴴ * oInMat C = 1 := by
  ext x x'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, oInMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.append x (fun _ : Fin C.nanc => false))]
  · simp only [if_true, star_one, one_mul]
    by_cases h : x = x'
    · subst h; simp
    · rw [if_neg h, if_neg (fun h' => h ?_)]
      funext i
      have := congrFun h' (Fin.castAdd C.nanc i)
      simpa [Fin.append_left] using this
  · intro y _ hy; rw [if_neg hy, star_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The output selector of `ochan`. -/
def outR (C : OCirc G) (y : Fin (C.nin + C.nanc) → Bool) (z : Fin C.out.length → Bool) : Prop :=
  (fun j => y (C.out.get j)) = z

/-- The junk part of a basis string. -/
def junk (C : OCirc G) (y : Fin (C.nin + C.nanc) → Bool) : Fin (C.nin + C.nanc) → Bool :=
  fun a => if a ∈ C.out then false else y a

open Classical in
theorem ochan_eq_kraus (C : OCirc G) (τ : Matrix (Fin C.nin → Bool) (Fin C.nin → Bool) ℂ) :
    ochan noO C τ = Matrix.of fun z z' => ∑ y, ∑ y',
      if outR C y z ∧ outR C y' z' ∧ junk C y = junk C y' then
        (oCircUnitary noO C * oInMat C * τ * (oCircUnitary noO C * oInMat C)ᴴ) y y' else 0 := by
  ext z z'
  simp only [ochan, Matrix.of_apply]
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun y' _ => if_congr ?_ rfl rfl))
  constructor
  · rintro ⟨h1, h2, h3⟩; refine ⟨h1, h2, ?_⟩; funext a
    show (if a ∈ C.out then false else y a) = (if a ∈ C.out then false else y' a)
    by_cases ha : a ∈ C.out
    · rw [if_pos ha, if_pos ha]
    · rw [if_neg ha, if_neg ha, h3 a ha]
  · rintro ⟨h1, h2, h3⟩; refine ⟨h1, h2, fun a ha => ?_⟩
    have := congrFun h3 a
    change (if a ∈ C.out then false else y a) = (if a ∈ C.out then false else y' a) at this
    rwa [if_neg ha, if_neg ha] at this

open Classical in
theorem ochan_psd (C : OCirc G) (τ : Matrix (Fin C.nin → Bool) (Fin C.nin → Bool) ℂ)
    (hτ : τ.PosSemidef) : (ochan noO C τ).PosSemidef := by
  rw [ochan_eq_kraus]
  exact kraus_psd (fun y z => outR C y z) (junk C) _ (hτ.mul_mul_conjTranspose_same _)

open Classical in
theorem ochan_trace (C : OCirc G) (τ : Matrix (Fin C.nin → Bool) (Fin C.nin → Bool) ℂ) :
    (ochan noO C τ).trace = τ.trace := by
  have hVV : (oCircUnitary noO C * oInMat C)ᴴ * (oCircUnitary noO C * oInMat C) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (oCircUnitary noO C)ᴴ,
      ← Matrix.star_eq_conjTranspose, oCircUnitary_unitary, Matrix.one_mul, oInMat_iso]
  have hσ : (oCircUnitary noO C * oInMat C * τ * (oCircUnitary noO C * oInMat C)ᴴ).trace =
      τ.trace := by
    rw [Matrix.trace_mul_cycle, hVV, Matrix.one_mul]
  rw [← hσ]
  simp only [Matrix.trace, Matrix.diag, ochan, Matrix.of_apply]
  set σ := oCircUnitary noO C * oInMat C * τ * (oCircUnitary noO C * oInMat C)ᴴ
  have key : ∀ (z : Fin C.out.length → Bool) (y y' : Fin (C.nin + C.nanc) → Bool),
      ((fun j => y (C.out.get j)) = z ∧ (fun j => y' (C.out.get j)) = z ∧
        ∀ a, a ∉ C.out → y a = y' a) ↔ (y' = y ∧ (fun j => y (C.out.get j)) = z) := by
    intro z y y'
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, h1⟩
      funext a
      by_cases ha : a ∈ C.out
      · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
        have e1 := congrFun h1 j
        have e2 := congrFun h2 j
        rw [e1, e2]
      · exact (h3 a ha).symm
    · rintro ⟨rfl, h⟩; exact ⟨h, h, fun _ _ => rfl⟩
  have : ∀ z : Fin C.out.length → Bool, (∑ y, ∑ y',
      if ((fun j => y (C.out.get j)) = z ∧ (fun j => y' (C.out.get j)) = z ∧
        ∀ a, a ∉ C.out → y a = y' a) then σ y y' else 0) =
      ∑ y, if (fun j => y (C.out.get j)) = z then σ y y else 0 := by
    intro z
    refine Finset.sum_congr rfl (fun y _ => ?_)
    simp_rw [key z y]
    rw [Finset.sum_eq_single y]
    · simp
    · intro y' _ hy'; simp [hy']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl (fun z _ => this z), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.sum_ite_eq]
  simp

/-- The conjugated input `V τ V†` inside `ochan`. -/
noncomputable def sig (C : OCirc G) (τ : Matrix (Fin C.nin → Bool) (Fin C.nin → Bool) ℂ) :
    Matrix (Fin (C.nin + C.nanc) → Bool) (Fin (C.nin + C.nanc) → Bool) ℂ :=
  oCircUnitary noO C * oInMat C * τ * (oCircUnitary noO C * oInMat C)ᴴ

open Classical in
theorem ochan_diag (C : OCirc G) (τ : Matrix (Fin C.nin → Bool) (Fin C.nin → Bool) ℂ)
    (z : Fin C.out.length → Bool) :
    (ochan noO C τ) z z = ∑ y, if (fun j => y (C.out.get j)) = z then sig C τ y y else 0 := by
  simp only [ochan, Matrix.of_apply, sig]
  set σ := oCircUnitary noO C * oInMat C * τ * (oCircUnitary noO C * oInMat C)ᴴ
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.sum_eq_single y]
  · simp
  · intro y' _ hy'
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    apply hy'
    funext a
    by_cases ha : a ∈ C.out
    · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
      have e1 := congrFun h1 j
      have e2 := congrFun h2 j
      rw [e1, e2]
    · exact (h3 a ha).symm
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### linearity of `fit`, `ochan`, runs -/

open Classical in
theorem fit_add {n m : ℕ} (M N : Matrix (DecCosetMoE.Bits n) (DecCosetMoE.Bits n) ℂ) :
    (fit (M + N) : Matrix (DecCosetMoE.Bits m) (DecCosetMoE.Bits m) ℂ) = fit M + fit N := by
  ext b b'
  simp only [fit, Matrix.of_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ => ?_))
  split_ifs <;> simp

open Classical in
theorem fit_smul {n m : ℕ} (c : ℂ) (M : Matrix (DecCosetMoE.Bits n) (DecCosetMoE.Bits n) ℂ) :
    (fit (c • M) : Matrix (DecCosetMoE.Bits m) (DecCosetMoE.Bits m) ℂ) = c • fit M := by
  ext b b'
  simp only [fit, Matrix.of_apply, Matrix.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ => ?_))
  split_ifs <;> simp

open Classical in
theorem ochan_add (C : OCirc G) (τ1 τ2 : Matrix (Fin C.nin → Bool) (Fin C.nin → Bool) ℂ) :
    ochan noO C (τ1 + τ2) = ochan noO C τ1 + ochan noO C τ2 := by
  ext z z'
  simp only [ochan, Matrix.of_apply, Matrix.add_apply, Matrix.mul_add, Matrix.add_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ => ?_))
  split_ifs <;> simp

open Classical in
theorem ochan_smul (C : OCirc G) (c : ℂ) (τ : Matrix (Fin C.nin → Bool) (Fin C.nin → Bool) ℂ) :
    ochan noO C (c • τ) = c • ochan noO C τ := by
  ext z z'
  simp only [ochan, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ => ?_))
  split_ifs <;> simp

theorem run_add (P : Prog G) (n : ℕ) (M N : Matrix (DecCosetMoE.Bits n) (DecCosetMoE.Bits n) ℂ)
    (y : DecCosetMoE.Bits P.k) :
    P.run noO ⟨n, M + N⟩ y = P.run noO ⟨n, M⟩ y + P.run noO ⟨n, N⟩ y := by
  ext a b
  simp only [Prog.run, fit_add, ochan_add, Matrix.of_apply, Matrix.add_apply]

theorem run_smul (P : Prog G) (n : ℕ) (c : ℂ) (M : Matrix (DecCosetMoE.Bits n) (DecCosetMoE.Bits n) ℂ)
    (y : DecCosetMoE.Bits P.k) :
    P.run noO ⟨n, c • M⟩ y = c • P.run noO ⟨n, M⟩ y := by
  ext a b
  simp only [Prog.run, fit_smul, ochan_smul, Matrix.of_apply, Matrix.smul_apply]

/-- `join3` as an equivalence. -/
def join3Equiv {k r1 r2 L : ℕ} (hL : L = k + r1 + r2) :
    DecCosetMoE.Bits k × (DecCosetMoE.Bits r1 × DecCosetMoE.Bits r2) ≃ DecCosetMoE.Bits L where
  toFun p := join3 hL p.1 p.2.1 p.2.2
  invFun z := (fun i => z ⟨i.val, by omega⟩, fun i => z ⟨k + i.val, by omega⟩,
    fun i => z ⟨k + r1 + i.val, by omega⟩)
  left_inv p := by
    obtain ⟨y, a, b⟩ := p
    simp only [join3, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> funext i
    · simp [i.isLt]
    · rw [dif_neg (by omega), dif_pos (by omega)]
      congr 1; ext; simp
    · rw [dif_neg (by omega), dif_neg (by omega)]
      congr 1; ext; simp; omega
  right_inv z := by
    funext i
    simp only [join3]
    split_ifs with h1 h2
    · rfl
    · congr 1; ext; simp; omega
    · congr 1; ext; simp; omega

theorem sum_blocks {k r1 r2 L : ℕ} (hL : L = k + r1 + r2) (f : DecCosetMoE.Bits L → ℂ) :
    ∑ y : DecCosetMoE.Bits k, ∑ a : DecCosetMoE.Bits r1 × DecCosetMoE.Bits r2,
      f (join3 hL y a.1 a.2) = ∑ z, f z := by
  rw [← Fintype.sum_prod_type']
  exact (join3Equiv hL).sum_comp f

theorem run_trace (P : Prog G) (ρ : QSt) (y : DecCosetMoE.Bits P.k) :
    (P.run noO ρ y).trace = ∑ a : DecCosetMoE.Bits P.r1 × DecCosetMoE.Bits P.r2,
      (ochan noO P.C (fit ρ.mat)) (join3 P.L_eq y a.1 a.2) (join3 P.L_eq y a.1 a.2) := by
  simp [Prog.run, Matrix.trace]

theorem run_trace_sum (P : Prog G) (ρ : QSt) :
    ∑ y : DecCosetMoE.Bits P.k, (P.run noO ρ y).trace = ρ.mat.trace := by
  rw [Finset.sum_congr rfl (fun y _ => run_trace P ρ y)]
  rw [sum_blocks (L := P.C.out.length) P.L_eq (fun z => (ochan noO P.C (fit ρ.mat)) z z)]
  have := ochan_trace P.C (fit ρ.mat)
  rw [fit_trace] at this
  exact this

theorem run_trace_nonneg (P : Prog G) (ρ : QSt) (hρ : ρ.mat.PosSemidef) (y : DecCosetMoE.Bits P.k) :
    0 ≤ (P.run noO ρ y).trace := by
  rw [run_trace]
  exact Finset.sum_nonneg (fun a _ => (ochan_psd P.C _ (fit_psd _ hρ)).diag_nonneg)

/-! ### QAlg level -/

open Classical in
/-- `Pr[E]` on the run of `A` with input register `ρ` (as a complex number). -/
noncomputable def prE (A : QAlg G) (x : Str) (ρ : QSt) (E : Str → Prop) : ℂ :=
  A.runSplit noO x ρ (fun y σ => if E y then σ.mat.trace else 0)

theorem trace_unit_block (t : ℂ) :
    (Matrix.of fun (_ : DecCosetMoE.Bits 0 × DecCosetMoE.Bits 0)
      (_ : DecCosetMoE.Bits 0 × DecCosetMoE.Bits 0) => t).trace = t := by
  simp [Matrix.trace]

open Classical in
theorem prE_nonneg (A : QAlg G) (x : Str) (ρ : QSt) (hρ : ρ.mat.PosSemidef) (E : Str → Prop) :
    0 ≤ prE A x ρ E := by
  unfold prE QAlg.runSplit
  split
  · exact Finset.sum_nonneg (fun y _ => by
      dsimp only
      split_ifs
      · exact run_trace_nonneg _ ρ hρ y
      · exact le_refl 0)
  · dsimp only
    split_ifs
    · rw [trace_unit_block]; exact hρ.trace_nonneg
    · exact le_refl 0

open Classical in
theorem prE_compl (A : QAlg G) (x : Str) (ρ : QSt) (E : Str → Prop) :
    prE A x ρ E + prE A x ρ (fun y => ¬ E y) = ρ.mat.trace := by
  unfold prE QAlg.runSplit
  split
  · rw [← Finset.sum_add_distrib, ← run_trace_sum _ ρ]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    by_cases h : E (List.ofFn y) <;> simp [h]
  · by_cases h : E [] <;> simp [h, trace_unit_block]

open Classical in
theorem prE_add (A : QAlg G) (x : Str) (n : ℕ)
    (M N : Matrix (DecCosetMoE.Bits n) (DecCosetMoE.Bits n) ℂ) (E : Str → Prop) :
    prE A x ⟨n, M + N⟩ E = prE A x ⟨n, M⟩ E + prE A x ⟨n, N⟩ E := by
  unfold prE QAlg.runSplit
  split
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    by_cases h : E (List.ofFn y) <;> simp [h, run_add, Matrix.trace_add]
  · by_cases h : E [] <;> simp [h, trace_unit_block, Matrix.trace_add]

open Classical in
theorem prE_smul (A : QAlg G) (x : Str) (n : ℕ) (c : ℂ)
    (M : Matrix (DecCosetMoE.Bits n) (DecCosetMoE.Bits n) ℂ) (E : Str → Prop) :
    prE A x ⟨n, c • M⟩ E = c • prE A x ⟨n, M⟩ E := by
  unfold prE QAlg.runSplit
  split
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    by_cases h : E (List.ofFn y) <;> simp [h, run_smul, Matrix.trace_smul]
  · by_cases h : E [] <;> simp [h, trace_unit_block, Matrix.trace_smul]

open Classical in
theorem povm_trace (A : QAlg G) (x : Str) (n : ℕ) (E : Str → Prop)
    (M : Matrix (DecCosetMoE.Bits n) (DecCosetMoE.Bits n) ℂ) :
    (A.povm noO x n E * M).trace = prE A x ⟨n, M⟩ E := by
  let Φ : Matrix (DecCosetMoE.Bits n) (DecCosetMoE.Bits n) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M => prE A x ⟨n, M⟩ E
      map_add' := fun M N => prE_add A x n M N E
      map_smul' := fun c M => prE_smul A x n c M E }
  have hΦ : ∀ M, prE A x ⟨n, M⟩ E = Φ M := fun _ => rfl
  have hpovm : ∀ a b, A.povm noO x n E a b = Φ (Matrix.single b a 1) := fun _ _ => rfl
  rw [hΦ]
  conv_rhs => rw [Matrix.matrix_eq_sum_single M]
  rw [map_sum]
  simp only [map_sum, Matrix.trace, Matrix.diag, Matrix.mul_apply, hpovm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [show Matrix.single i j (M i j) = M i j • Matrix.single i j (1:ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

theorem outDist_nonneg (A : QAlg G) (x : Str) (s : Str) : 0 ≤ (A.outDist noO x) s := by
  unfold QAlg.outDist QAlg.runSplit
  split
  · rw [Finsupp.finsetSum_apply]
    refine Finset.sum_nonneg (fun y _ => ?_)
    rw [Finsupp.single_apply]
    split_ifs
    · exact (Complex.nonneg_iff.mp (run_trace_nonneg _ QSt.unit
        (by simpa [QSt.unit] using Matrix.PosSemidef.one) y)).1
    · exact le_refl 0
  · rw [Finsupp.single_apply]
    split_ifs
    · simp [BiSt.tr, reTr, trace_unit_block, QSt.unit, Matrix.trace]
    · exact le_refl 0

theorem outDist_sum (A : QAlg G) (x : Str) : (A.outDist noO x).sum (fun _ p => p) = 1 := by
  unfold QAlg.outDist QAlg.runSplit
  split
  next P hP =>
    dsimp only
    rw [← Finsupp.sum_finsetSum_index (h := fun _ p => p) (fun _ => rfl) (fun _ _ _ => rfl)]
    simp only [Finsupp.sum_single_index]
    have h := run_trace_sum P QSt.unit
    have h2 := congrArg Complex.re h
    rw [Complex.re_sum] at h2
    simp only [BiSt.tr, reTr]
    rw [h2]
    simp [QSt.unit, Matrix.trace]
    rfl
  next =>
    dsimp only
    rw [Finsupp.sum_single_index rfl]
    simp only [BiSt.tr, reTr, trace_unit_block, QSt.unit]
    simp [Matrix.trace]
    rfl

/-! ### parsing of descriptions -/

theorem encNat_prefix : ∀ (a b : ℕ) (r r' : Str), encNat a ++ r = encNat b ++ r' → a = b ∧ r = r'
  | 0, 0, r, r', h => by simpa [encNat] using h
  | 0, b+1, r, r', h => by simp [encNat, List.replicate_succ] at h
  | a+1, 0, r, r', h => by simp [encNat, List.replicate_succ] at h
  | a+1, b+1, r, r', h => by
      have h' : encNat a ++ r = encNat b ++ r' := by
        simpa [encNat, List.replicate_succ] using h
      obtain ⟨h1, h2⟩ := encNat_prefix a b r r' h'
      exact ⟨by omega, h2⟩

theorem encNat_inj {a b : ℕ} (h : encNat a = encNat b) : a = b :=
  (encNat_prefix a b [] [] (by simpa using h)).1

/-- One component of `tup`. -/
def encComp (u : Str) : Str := u.flatMap (fun b => [true, b]) ++ [false, false]

theorem encComp_prefix : ∀ (u u' : Str) (r r' : Str), encComp u ++ r = encComp u' ++ r' →
    u = u' ∧ r = r'
  | [], [], r, r', h => by simpa [encComp] using h
  | [], b :: u', r, r', h => by simp [encComp] at h
  | b :: u, [], r, r', h => by simp [encComp] at h
  | b :: u, b' :: u', r, r', h => by
      simp only [encComp, List.flatMap_cons, List.cons_append, List.append_assoc,
        List.cons.injEq, true_and] at h
      obtain ⟨hb, h⟩ := h
      have h' : encComp u ++ r = encComp u' ++ r' := by
        simpa [encComp, List.append_assoc] using h
      obtain ⟨h1, h2⟩ := encComp_prefix u u' r r' h'
      exact ⟨by rw [hb, h1], h2⟩

theorem tup_cons (u : Str) (l : List Str) : tup (u :: l) = encComp u ++ tup l := by
  simp [tup, encComp, List.flatMap_cons]

theorem tup_inj : ∀ (l l' : List Str), tup l = tup l' → l = l'
  | [], [], _ => rfl
  | [], u' :: l', h => by
      rw [tup_cons] at h
      simp [tup, encComp] at h
  | u :: l, [], h => by
      rw [tup_cons] at h
      simp [tup, encComp] at h
  | u :: l, u' :: l', h => by
      rw [tup_cons, tup_cons] at h
      obtain ⟨h1, h2⟩ := encComp_prefix u u' _ _ h
      rw [h1, tup_inj l l' h2]

/-! ### the constant decryptor `One` (always outputs `[true]`) -/

/-- The embedding of the `X` gate on the single wire. -/
def e1 (G : GateSet) : Fin (G.arity G.gX) ↪ Fin (0 + 1) :=
  ⟨fun _ => 0, fun a b _ => by
    have h1 := G.arity_gX; have ha := a.isLt; have hb := b.isLt
    exact Fin.ext (by omega)⟩

/-- One ancilla, flipped by `X`, measured. -/
def C1 (G : GateSet) : OCirc G where
  nin := 0
  nanc := 1
  gates := [OGate.gate ⟨G.gX, e1 G⟩]
  out := [0]
  out_nodup := List.nodup_singleton _

/-- The program: the single wire is the classical output. -/
def P1 (G : GateSet) : Prog G := ⟨C1 G, 1, 0⟩

/-- The QPT algorithm that ignores its inputs and outputs `[true]`. -/
noncomputable def One (G : GateSet) : QAlg G where
  gen := fun _ => encProg (P1 G)
  gen_poly := ⟨(OAI.MetricKMedian.Binary.PolyProgram.constant id id (encProg (P1 G))).stock⟩

open Classical in
theorem run_P1like (P : Prog G) (hP : encProg P = encProg (P1 G)) (ρ : QSt) (E : Str → Prop) :
    (∑ y : DecCosetMoE.Bits P.k, if E (List.ofFn y) then (P.run noO ρ y).trace else 0) =
      if E [true] then ρ.mat.trace else 0 := by
  obtain ⟨⟨nin, nanc, gates, out, hnd⟩, ncl, n1⟩ := P
  have h3 := tup_inj _ _ hP
  simp only [List.cons.injEq, and_true] at h3
  obtain ⟨hC, hncl, hn1⟩ := h3
  have hncl' : ncl = 1 := encNat_inj hncl
  have hn1' : n1 = 0 := encNat_inj hn1
  subst hncl' hn1'
  simp only [oEncCirc, P1, C1, List.append_assoc] at hC
  obtain ⟨hnin, hC⟩ := encNat_prefix _ _ _ _ hC
  subst hnin
  obtain ⟨hnanc, hC⟩ := encNat_prefix _ _ _ _ hC
  subst hnanc
  obtain ⟨hlen, hC⟩ := encNat_prefix _ _ _ _ hC
  obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hlen
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc] at hC
  obtain ⟨hw, hC⟩ := encNat_prefix _ _ _ _ hC
  obtain ⟨hglen, hC⟩ := encNat_prefix _ _ _ _ hC
  obtain ⟨g', rfl⟩ := List.length_eq_one_iff.mp hglen
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil] at hC
  cases g' with
  | query m w' =>
    simp only [encOGate, List.append_assoc] at hC
    exact absurd (encNat_prefix _ _ _ _ hC).1 (by norm_num)
  | gate g =>
    simp only [encOGate] at hC
    have hC2 := (encNat_prefix _ _ _ _ hC).2
    simp only [encGate] at hC2
    have hi := (encNat_prefix _ _ _ _ hC2).1
    obtain ⟨i, e⟩ := g
    have hi' : i = G.gX := Fin.ext hi
    subst hi'
    have hw0 : w = 0 := Fin.ext hw
    have huniq : ∀ a b : Fin (0 + 1), a = b := fun a b => Fin.ext (by omega)
    have j0 : Fin (G.arity G.gX) := ⟨0, by rw [G.arity_gX]; omega⟩
    have happ : ∀ (x : Fin 0 → Bool) (a : Fin (0 + 1)), Fin.append x (fun _ : Fin 1 => false) a = false := by
      intro x a
      have : a = Fin.natAdd 0 (0 : Fin 1) := huniq _ _
      rw [this, Fin.append_right]
    have hV : ∀ (u : Fin (0 + 1) → Bool) (x : Fin 0 → Bool),
        (oCircUnitary noO (⟨0, 1, [OGate.gate ⟨G.gX, e⟩], [w], hnd⟩ : OCirc G) *
          oInMat (⟨0, 1, [OGate.gate ⟨G.gX, e⟩], [w], hnd⟩ : OCirc G)) u x =
          if u w = true then 1 else 0 := by
      intro u x
      simp only [oCircUnitary, List.foldl_cons, List.foldl_nil, ogateMat, Matrix.mul_one,
        Matrix.mul_apply, oInMat, Matrix.of_apply]
      rw [Finset.sum_eq_single (Fin.append x (fun _ : Fin 1 => false))]
      · simp only [if_true, mul_one, gateMat, Matrix.of_apply]
        rw [if_pos (fun a ha => absurd ⟨j0, huniq _ _⟩ ha), G.mat_gX]
        simp only [happ, Bool.not_false]
        by_cases hu : u w = true
        · rw [if_pos hu, if_pos (fun j => by rw [huniq (e j) w]; exact hu)]
        · rw [if_neg hu, if_neg (fun h => hu (by have := h j0; rwa [huniq (e j0) w] at this))]
      · intro v _ hv; rw [if_neg hv, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hfit : ∀ x x' : Fin 0 → Bool,
        (fit ρ.mat : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) x x' = ρ.mat.trace := by
      intro x x'
      have h := fit_trace (m := 0) ρ.mat
      rw [Matrix.trace, Fintype.sum_unique] at h
      rw [← h]
      exact congrArg₂ (fit ρ.mat) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    have hσ : ∀ u : Fin (0 + 1) → Bool, sig (⟨0, 1, [OGate.gate ⟨G.gX, e⟩], [w], hnd⟩ : OCirc G) (fit ρ.mat) u u =
          if u w = true then ρ.mat.trace else 0 := by
      intro u
      simp only [sig, Matrix.mul_apply, Matrix.conjTranspose_apply, hV, Fintype.sum_unique]
      by_cases hu : u w = true
      · simp only [hu, if_true, one_mul, star_one, mul_one]
        exact hfit _ _
      · simp [hu]
    have hdiag : ∀ z : Fin (⟨0, 1, [OGate.gate ⟨G.gX, e⟩], [w], hnd⟩ : OCirc G).out.length → Bool, (ochan noO (⟨0, 1, [OGate.gate ⟨G.gX, e⟩], [w], hnd⟩ : OCirc G) (fit ρ.mat)) z z =
        if z ⟨0, by simp⟩ = true then ρ.mat.trace else 0 := by
      intro z
      rw [ochan_diag]
      simp only [hσ]
      rw [Finset.sum_eq_single (fun _ => z ⟨0, by simp⟩)]
      · rw [if_pos]
        funext j
        have hj : j = ⟨0, by simp⟩ := Fin.ext (by have : j.val < 1 := j.isLt; simp)
        subst hj
        rfl
      · intro u _ hu
        rw [if_neg]
        intro h
        apply hu
        funext a
        rw [huniq a w]
        exact congrFun h ⟨0, by simp⟩
      · intro h; exact absurd (Finset.mem_univ _) h
    have hk : Prog.k (⟨(⟨0, 1, [OGate.gate ⟨G.gX, e⟩], [w], hnd⟩ : OCirc G), 1, 0⟩ : Prog G) = 1 := rfl
    have hrun : ∀ y : DecCosetMoE.Bits (Prog.k (⟨(⟨0, 1, [OGate.gate ⟨G.gX, e⟩], [w], hnd⟩ : OCirc G), 1, 0⟩ : Prog G)),
        (Prog.run (⟨(⟨0, 1, [OGate.gate ⟨G.gX, e⟩], [w], hnd⟩ : OCirc G), 1, 0⟩ : Prog G) noO ρ y).trace =
          if y ⟨0, by rw [hk]; omega⟩ = true then ρ.mat.trace else 0 := by
      intro y
      rw [run_trace]
      rw [Finset.sum_eq_single (fun _ => false, fun _ => false)]
      · rw [hdiag]
        simp only [join3]
        rfl
      · intro a _ ha
        exact absurd (Prod.ext (funext fun i => (Fin.cast (rfl : _ = 0) i).elim0)
          (funext fun i => (Fin.cast (rfl : _ = 0) i).elim0)) ha
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [hrun]
    rw [Finset.sum_eq_single (fun _ => true)]
    · rw [if_pos rfl]
      rfl
    · intro y _ hy
      have hy0 : y ⟨0, by rw [hk]; omega⟩ = false := by
        by_contra hc
        apply hy
        funext i
        have : i = ⟨0, by rw [hk]; omega⟩ := Fin.ext (by have : i.val < 1 := i.isLt; simp; omega)
        rw [this]
        simpa using hc
      simp [hy0]
    · intro h; exact absurd (Finset.mem_univ _) h

open Classical in
theorem prE_One (x : Str) (ρ : QSt) (E : Str → Prop) :
    prE (One G) x ρ E = if E [true] then ρ.mat.trace else 0 := by
  have hex : ∃ P : Prog G, encProg P = encProg (P1 G) := ⟨P1 G, rfl⟩
  unfold prE QAlg.runSplit
  have hdec : decProg G ((One G).gen x) = some hex.choose := by
    simp only [One, decProg]; exact dif_pos hex
  rw [hdec]
  exact run_P1like _ hex.choose_spec ρ E

open Classical in
theorem povm_One (x : Str) (n : ℕ) (t : Bool) :
    (One G).povm noO x n (· = bstr t) = if t then 1 else 0 := by
  ext a' a
  simp only [QAlg.povm, Matrix.of_apply]
  have h := prE_One (G := G) x ⟨n, Matrix.single a a' 1⟩ (· = bstr t)
  unfold prE at h
  rw [h]
  cases t
  · simp [bstr]
  · simp only [bstr, if_true]
    by_cases h : a = a'
    · subst h; simp [Matrix.trace_single_eq_same, Matrix.one_apply]
    · rw [Matrix.trace_single_eq_of_ne _ _ _ h, Matrix.one_apply, if_neg (Ne.symm h)]

/-! ### bounds on `prE` -/

open Classical in
theorem prE_le_trace (A : QAlg G) (x : Str) (ρ : QSt) (hρ : ρ.mat.PosSemidef) (E : Str → Prop) :
    prE A x ρ E ≤ ρ.mat.trace := by
  rw [← prE_compl A x ρ E]
  exact le_add_of_nonneg_right (prE_nonneg A x ρ hρ _)

open Classical in
theorem prE_disj (A : QAlg G) (x : Str) (ρ : QSt) (E1 E2 : Str → Prop)
    (h : ∀ y, ¬ (E1 y ∧ E2 y)) :
    prE A x ρ E1 + prE A x ρ E2 = prE A x ρ (fun y => E1 y ∨ E2 y) := by
  unfold prE QAlg.runSplit
  split
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    by_cases h1 : E1 (List.ofFn y)
    · have h2 : ¬ E2 (List.ofFn y) := fun h2 => h _ ⟨h1, h2⟩
      simp [h1, h2]
    · by_cases h2 : E2 (List.ofFn y) <;> simp [h1, h2]
  · by_cases h1 : E1 []
    · have h2 : ¬ E2 [] := fun h2 => h _ ⟨h1, h2⟩
      simp [h1, h2]
    · by_cases h2 : E2 [] <;> simp [h1, h2]

/-- Real and imaginary parts of a nonnegative complex number. -/
theorem cnonneg {z : ℂ} (h : 0 ≤ z) : 0 ≤ z.re ∧ z.im = 0 :=
  ⟨(Complex.nonneg_iff.mp h).1, (Complex.nonneg_iff.mp h).2.symm⟩

theorem cle {z w : ℂ} (h : z ≤ w) : z.re ≤ w.re := (Complex.le_def.mp h).1

/-- The joint acceptance on a product state. -/
theorem jointAcc_prod {n m : ℕ} (MB ρ : Matrix (DecCosetMoE.Bits n) (DecCosetMoE.Bits n) ℂ)
    (MC τ : Matrix (DecCosetMoE.Bits m) (DecCosetMoE.Bits m) ℂ) :
    reTr ((MB ⊗ₖ MC) * (ρ ⊗ₖ τ)) = ((MB * ρ).trace * (MC * τ).trace).re := by
  rw [reTr, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

/-- The dummy state `|0⟩⟨0|` on one qubit. -/
def e0 : Matrix (DecCosetMoE.Bits 1) (DecCosetMoE.Bits 1) ℂ :=
  Matrix.single (fun _ => false) (fun _ => false) 1

theorem e0_psd : e0.PosSemidef := by
  unfold e0
  rw [Matrix.single_eq_single_vecMulVec_single]
  have := Matrix.posSemidef_vecMulVec_self_star (Pi.single (fun _ : Fin 1 => false) (1 : ℂ))
  simpa using this

theorem e0_trace : e0.trace = 1 := by
  simp [e0, Matrix.trace, Matrix.single_apply]

/-! ### distribution algebra -/

theorem exp_eq_sum (d : FDist) (g : Str → ℝ) : d.exp g = ∑ s ∈ d.support, d s * g s := rfl

theorem exp_mono (d : FDist) (hd0 : ∀ s, 0 ≤ d s) {f g : Str → ℝ} (h : ∀ s, f s ≤ g s) :
    d.exp f ≤ d.exp g := by
  rw [exp_eq_sum, exp_eq_sum]
  exact Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (h s) (hd0 s))

theorem sum_one (d : FDist) (hd1 : d.sum (fun _ p => p) = 1) : ∑ s ∈ d.support, d s = 1 := hd1

theorem le_one_of (d : FDist) (hd0 : ∀ s, 0 ≤ d s) (hd1 : d.sum (fun _ p => p) = 1) (x : Str) :
    d x ≤ 1 := by
  by_cases hx : x ∈ d.support
  · rw [← sum_one d hd1]
    exact Finset.single_le_sum (fun s _ => hd0 s) hx
  · rw [Finsupp.notMem_support_iff.mp hx]; norm_num

theorem collP_eq (d : FDist) : collP d = ∑ s ∈ d.support, d s ^ 2 := rfl

open Classical in
theorem inner_sum (d : FDist) (hd1 : d.sum (fun _ p => p) = 1) (x : Str) (hx : x ∈ d.support)
    (q0 q1 : ℝ) :
    (∑ y ∈ d.support, d y * (if decide (x = y) then q1 else q0)) = d x * q1 + (1 - d x) * q0 := by
  have : ∀ y ∈ d.support, d y * (if decide (x = y) then q1 else q0) =
      d y * q0 + (if x = y then d y * (q1 - q0) else 0) := by
    intro y _
    by_cases h : x = y
    · subst h; simp; ring
    · simp [h]
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_mul, sum_one d hd1,
    Finset.sum_ite_eq d.support x (fun y => d y * (q1 - q0)), if_pos hx]
  ring

open Classical in
theorem final_bound (d : FDist) (hd0 : ∀ s, 0 ≤ d s) (hd1 : d.sum (fun _ p => p) = 1)
    (q : Str → Bool → ℝ) (hq0 : ∀ x t, 0 ≤ q x t) (hq1 : ∀ x, q x false + q x true ≤ 1) :
    d.exp (fun y => 1 / 2 * q y true + 1 / 2 * d.exp (fun x => q x (decide (x = y)))) ≤
      1 / 2 + collP d / 2 := by
  have hq : ∀ x y, q x (decide (x = y)) = if decide (x = y) then q x true else q x false := by
    intro x y; by_cases h : x = y <;> simp [h]
  simp only [exp_eq_sum, collP_eq, hq]
  -- swap the double sum
  have hswap : (∑ y ∈ d.support, d y * (1 / 2 * q y true + 1 / 2 * ∑ x ∈ d.support,
      d x * (if decide (x = y) then q x true else q x false))) =
      ∑ x ∈ d.support, d x * (1 / 2 * q x true + 1 / 2 * (d x * q x true + (1 - d x) * q x false)) := by
    have e1 : (∑ y ∈ d.support, d y * (1 / 2 * q y true + 1 / 2 * ∑ x ∈ d.support,
        d x * (if decide (x = y) then q x true else q x false))) =
        (∑ y ∈ d.support, d y * (1 / 2 * q y true)) + 1 / 2 * ∑ y ∈ d.support, ∑ x ∈ d.support,
          d y * (d x * (if decide (x = y) then q x true else q x false)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [e1, Finset.sum_comm]
    have e2 : ∀ x ∈ d.support, (∑ y ∈ d.support, d y * (d x * (if decide (x = y) then q x true
        else q x false))) = d x * (d x * q x true + (1 - d x) * q x false) := by
      intro x hx
      rw [← inner_sum d hd1 x hx, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => by ring)
    rw [Finset.sum_congr rfl e2, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => by ring)
  rw [hswap]
  have hpt : ∀ x ∈ d.support, d x * (1 / 2 * q x true + 1 / 2 * (d x * q x true +
      (1 - d x) * q x false)) ≤ d x * (1 / 2 + d x / 2) := by
    intro x _
    have h0 := hd0 x
    have h1 := le_one_of d hd0 hd1 x
    have a0 := hq0 x false
    have a1 := hq0 x true
    have a2 := hq1 x
    apply mul_le_mul_of_nonneg_left _ h0
    nlinarith
  calc _ ≤ ∑ x ∈ d.support, d x * (1 / 2 + d x / 2) := Finset.sum_le_sum hpt
    _ = 1 / 2 + (∑ s ∈ d.support, d s ^ 2) / 2 := by
      have : ∀ x ∈ d.support, d x * (1 / 2 + d x / 2) = d x / 2 + d x ^ 2 / 2 := by
        intro x _; ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
        sum_one d hd1]

open Classical in
theorem final_eq (d : FDist) (hd1 : d.sum (fun _ p => p) = 1) :
    d.exp (fun y => 1 / 2 * 1 + 1 / 2 * d.exp (fun x => if decide (x = y) then 1 else 0)) =
      1 / 2 + collP d / 2 := by
  simp only [exp_eq_sum, collP_eq]
  have : ∀ y ∈ d.support, d y * (1 / 2 * 1 + 1 / 2 * ∑ x ∈ d.support,
      d x * (if decide (x = y) then (1:ℝ) else 0)) = d y / 2 + d y ^ 2 / 2 := by
    intro y hy
    have h2 : (∑ x ∈ d.support, d x * (if decide (x = y) then (1:ℝ) else 0)) = d y := by
      have : ∀ x ∈ d.support, d x * (if decide (x = y) then (1:ℝ) else 0) =
          if x = y then d x else 0 := by
        intro x _; by_cases h : x = y <;> simp [h]
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' d.support y (fun x => d x), if_pos hy]
    rw [h2]; ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
    sum_one d hd1]

/-! ### the trivial experiment -/

open Classical in
/-- The uninformed receiver's acceptance of output `bstr t` on `|0⟩`. -/
noncomputable def qU (D : QAlg G) (lam : ℕ) (x : Str) (t : Bool) : ℝ :=
  (prE D (tup [unary lam, [], x]) ⟨1, e0⟩ (· = bstr t)).re

theorem qU_nonneg (D : QAlg G) (lam : ℕ) (x : Str) (t : Bool) : 0 ≤ qU D lam x t :=
  (cnonneg (prE_nonneg D _ ⟨1, e0⟩ e0_psd _)).1

theorem qU_sum (D : QAlg G) (lam : ℕ) (x : Str) : qU D lam x false + qU D lam x true ≤ 1 := by
  unfold qU
  rw [← Complex.add_re, prE_disj _ _ _ _ _ (fun y h => by
    have := h.1.symm.trans h.2; simp [bstr] at this)]
  have := cle (prE_le_trace D (tup [unary lam, [], x]) ⟨1, e0⟩ e0_psd
    (fun y => y = bstr false ∨ y = bstr true))
  have he : (⟨1, e0⟩ : QSt).mat.trace = 1 := e0_trace
  rw [he] at this
  simpa using this

open Classical in
theorem informed_le (D : QAlg G) (xx : Str) (ρ : QSt) (hρ : ρ.mat.PosSemidef) (o : Str) (p : ℂ)
    (hp : 0 ≤ p) :
    ((D.povm noO xx ρ.n (· = o) * ρ.mat).trace * p).re ≤ ρ.mat.trace.re * p.re := by
  rw [povm_trace]
  have hB0 := cnonneg (prE_nonneg D xx ⟨ρ.n, ρ.mat⟩ hρ (· = o))
  have hB1 := cle (prE_le_trace D xx ⟨ρ.n, ρ.mat⟩ hρ (· = o))
  have hp0 := cnonneg hp
  rw [Complex.mul_re, hB0.2, zero_mul, sub_zero]
  exact mul_le_mul_of_nonneg_right hB1 hp0.1

open Classical in
theorem informed_le' (D : QAlg G) (xx : Str) (ρ : QSt) (hρ : ρ.mat.PosSemidef) (o : Str) (p : ℂ)
    (hp : 0 ≤ p) :
    (p * (D.povm noO xx ρ.n (· = o) * ρ.mat).trace).re ≤ p.re * ρ.mat.trace.re := by
  rw [mul_comm p, mul_comm p.re]
  exact informed_le D xx ρ hρ o p hp

theorem recv_e0 (D : QAlg G) (lam : ℕ) (x : Str) (t : Bool) :
    0 ≤ (recv D noO lam [] x (bstr t) 1 * e0).trace ∧
      ((recv D noO lam [] x (bstr t) 1 * e0).trace).re = qU D lam x t := by
  unfold recv qU
  rw [povm_trace]
  exact ⟨prE_nonneg D _ ⟨1, e0⟩ e0_psd _, rfl⟩

theorem exp_smul (d : FDist) (r : ℝ) (f : Str → ℝ) : d.exp (fun x => r * f x) = r * d.exp f := by
  rw [exp_eq_sum, exp_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem obf_re_sum (CP : UPOScheme) (hCP : CP.Valid) (lam : ℕ) (C : BCirc) :
    ∑ c ∈ CP.obfSupp lam C, (CP.obf lam C c).mat.trace.re = 1 := by
  rw [← Complex.re_sum, hCP.2.1 lam C]; simp

theorem obf_re_nonneg (CP : UPOScheme) (hCP : CP.Valid) (lam : ℕ) (C : BCirc) (c : Str) :
    0 ≤ (CP.obf lam C c).mat.trace.re :=
  (cnonneg (hCP.1 lam C c).trace_nonneg).1

open Classical in
theorem inner_le (CP : UPOScheme) (hCP : CP.Valid) (d : FDist) (hd0 : ∀ s, 0 ≤ d s) (lam : ℕ)
    (pt : Str → BCirc) (side : Bool) (B C : QAlg G) (y : Str) :
    (∑ c ∈ CP.obfSupp lam (pt y), trivSplit (CP.obf lam (pt y) c) c side fun yB yC σ =>
      ∑ b : Bool, (1 / 2 : ℝ) * (if b then (fun g : Str → ℝ => g y) else d.exp) fun x =>
        jointAcc σ (recv B noO lam yB x (bstr (decide (x = y))))
          (recv C noO lam yC x (bstr (decide (x = y))))) ≤
      1 / 2 * (if side then qU C lam y true else qU B lam y true) +
        1 / 2 * d.exp (fun x => if side then qU C lam x (decide (x = y))
          else qU B lam x (decide (x = y))) := by
  set K := 1 / 2 * (if side then qU C lam y true else qU B lam y true) +
    1 / 2 * d.exp (fun x => if side then qU C lam x (decide (x = y))
      else qU B lam x (decide (x = y))) with hK
  have hterm : ∀ c ∈ CP.obfSupp lam (pt y), (trivSplit (CP.obf lam (pt y) c) c side fun yB yC σ =>
      ∑ b : Bool, (1 / 2 : ℝ) * (if b then (fun g : Str → ℝ => g y) else d.exp) fun x =>
        jointAcc σ (recv B noO lam yB x (bstr (decide (x = y))))
          (recv C noO lam yC x (bstr (decide (x = y))))) ≤
      (CP.obf lam (pt y) c).mat.trace.re * K := by
    intro c _
    set ρ := CP.obf lam (pt y) c
    have hρ : ρ.mat.PosSemidef := hCP.1 lam (pt y) c
    have hg : ∀ x, (trivSplit ρ c side fun yB yC σ => jointAcc σ
        (recv B noO lam yB x (bstr (decide (x = y)))) (recv C noO lam yC x (bstr (decide (x = y))))) ≤
        ρ.mat.trace.re * (if side then qU C lam x (decide (x = y))
          else qU B lam x (decide (x = y))) := by
      intro x
      cases side
      · simp only [trivSplit, Bool.false_eq_true, if_false, jointAcc]
        rw [show (Matrix.single (fun _ => false) (fun _ => false) 1 :
            Matrix (DecCosetMoE.Bits 1) (DecCosetMoE.Bits 1) ℂ) = e0 from rfl, jointAcc_prod]
        have h1 := recv_e0 B lam x (decide (x = y))
        have := informed_le' C (tup [unary lam, c, x]) ρ hρ (bstr (decide (x = y))) _ h1.1
        rw [h1.2] at this
        unfold recv at this ⊢
        linarith [this, mul_comm ρ.mat.trace.re (qU B lam x (decide (x = y)))]
      · simp only [trivSplit, if_true, jointAcc]
        rw [show (Matrix.single (fun _ => false) (fun _ => false) 1 :
            Matrix (DecCosetMoE.Bits 1) (DecCosetMoE.Bits 1) ℂ) = e0 from rfl, jointAcc_prod]
        have h1 := recv_e0 C lam x (decide (x = y))
        have := informed_le B (tup [unary lam, c, x]) ρ hρ (bstr (decide (x = y))) _ h1.1
        rw [h1.2] at this
        unfold recv at this ⊢
        linarith [this]
    have hsplit : (trivSplit ρ c side fun yB yC σ =>
        ∑ b : Bool, (1 / 2 : ℝ) * (if b then (fun g : Str → ℝ => g y) else d.exp) fun x =>
          jointAcc σ (recv B noO lam yB x (bstr (decide (x = y))))
            (recv C noO lam yC x (bstr (decide (x = y))))) =
        1 / 2 * (trivSplit ρ c side fun yB yC σ => jointAcc σ
          (recv B noO lam yB y (bstr (decide (y = y)))) (recv C noO lam yC y (bstr (decide (y = y))))) +
        1 / 2 * d.exp (fun x => trivSplit ρ c side fun yB yC σ => jointAcc σ
          (recv B noO lam yB x (bstr (decide (x = y)))) (recv C noO lam yC x (bstr (decide (x = y))))) := by
      cases side <;> simp [trivSplit, Fintype.sum_bool, add_comm]
    rw [hsplit]
    have h1 := hg y
    have h2 := exp_mono d hd0 hg
    rw [exp_smul] at h2
    have hyy : decide (y = y) = true := decide_eq_true rfl
    rw [hyy] at h1 ⊢
    rw [hK]
    linarith [h1, h2]
  calc _ ≤ ∑ c ∈ CP.obfSupp lam (pt y), (CP.obf lam (pt y) c).mat.trace.re * K :=
        Finset.sum_le_sum hterm
    _ = K := by rw [← Finset.sum_mul, obf_re_sum CP hCP, one_mul]

theorem pfWinTriv_le (CP : UPOScheme) (hCP : CP.Valid) (pt : Str → BCirc) (Ds : QAlg G) (lam : ℕ)
    (side : Bool) (B C : QAlg G) :
    pfWinTriv CP pt Ds side B C lam ≤ 1 / 2 + collP (Ds.outDist noO (unary lam)) / 2 := by
  have hd0 := outDist_nonneg Ds (unary lam)
  have hd1 := outDist_sum Ds (unary lam)
  unfold pfWinTriv
  refine le_trans (exp_mono _ hd0 (fun y => inner_le CP hCP _ hd0 lam pt side B C y)) ?_
  exact final_bound _ hd0 hd1 (fun x t => if side then qU C lam x t else qU B lam x t)
    (fun x t => by split_ifs <;> exact qU_nonneg _ _ _ _)
    (fun x => by split_ifs <;> exact qU_sum _ _ _)

open Classical in
theorem pfWinTriv_One (CP : UPOScheme) (hCP : CP.Valid) (pt : Str → BCirc) (Ds : QAlg G) (lam : ℕ) :
    pfWinTriv CP pt Ds true (One G) (One G) lam = 1 / 2 + collP (Ds.outDist noO (unary lam)) / 2 := by
  have hd1 := outDist_sum Ds (unary lam)
  rw [← final_eq _ hd1]
  unfold pfWinTriv
  set d := Ds.outDist noO (unary lam)
  have key : ∀ y, (∑ c ∈ CP.obfSupp lam (pt y), trivSplit (CP.obf lam (pt y) c) c true fun yB yC σ =>
      ∑ b : Bool, (1 / 2 : ℝ) * (if b then (fun g : Str → ℝ => g y) else d.exp) fun x =>
        jointAcc σ (recv (One G) noO lam yB x (bstr (decide (x = y))))
          (recv (One G) noO lam yC x (bstr (decide (x = y))))) =
      1 / 2 * 1 + 1 / 2 * d.exp (fun x => if decide (x = y) then 1 else 0) := by
    intro y
    have hc : ∀ c ∈ CP.obfSupp lam (pt y), (trivSplit (CP.obf lam (pt y) c) c true fun yB yC σ =>
        ∑ b : Bool, (1 / 2 : ℝ) * (if b then (fun g : Str → ℝ => g y) else d.exp) fun x =>
          jointAcc σ (recv (One G) noO lam yB x (bstr (decide (x = y))))
            (recv (One G) noO lam yC x (bstr (decide (x = y))))) =
        (CP.obf lam (pt y) c).mat.trace.re *
          (1 / 2 * 1 + 1 / 2 * d.exp (fun x => if decide (x = y) then 1 else 0)) := by
      intro c _
      set ρ := CP.obf lam (pt y) c
      have hg : ∀ x t, jointAcc ⟨ρ.n, 1, ρ.mat ⊗ₖ Matrix.single (fun _ => false) (fun _ => false) 1⟩
          (recv (One G) noO lam c x (bstr t)) (recv (One G) noO lam [] x (bstr t)) =
          ρ.mat.trace.re * (if t then 1 else 0) := by
        intro x t
        simp only [jointAcc, recv, povm_One]
        rw [show (Matrix.single (fun _ => false) (fun _ => false) 1 :
            Matrix (DecCosetMoE.Bits 1) (DecCosetMoE.Bits 1) ℂ) = e0 from rfl, jointAcc_prod]
        cases t <;> simp [e0_trace]
      have hyy : decide (y = y) = true := decide_eq_true rfl
      show (∑ b : Bool, (1 / 2 : ℝ) * (if b then (fun g : Str → ℝ => g y) else d.exp) fun x =>
          jointAcc ⟨ρ.n, 1, ρ.mat ⊗ₖ Matrix.single (fun _ => false) (fun _ => false) 1⟩
            (recv (One G) noO lam c x (bstr (decide (x = y))))
            (recv (One G) noO lam [] x (bstr (decide (x = y))))) = _
      simp only [hg, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      simp only [decide_true, ↓reduceIte]
      rw [exp_smul]
      ring
    rw [Finset.sum_congr rfl hc, ← Finset.sum_mul, obf_re_sum CP hCP, one_mul]
  exact congrArg (FDist.exp d) (funext key)

theorem pTriv_eq (CP : UPOScheme) (hCP : CP.Valid) (pt : Str → BCirc) (Ds : QAlg G) (lam : ℕ) :
    pTrivPF CP pt Ds lam = 1 / 2 + collP (Ds.outDist noO (unary lam)) / 2 := by
  unfold pTrivPF
  apply IsGreatest.csSup_eq
  refine ⟨⟨(true, One G, One G), pfWinTriv_One CP hCP pt Ds lam⟩, ?_⟩
  rintro _ ⟨⟨side, B, C⟩, rfl⟩
  exact pfWinTriv_le CP hCP pt Ds lam side B C

/-! ### min-entropy and negligibility -/

theorem support_nonempty (d : FDist) (hd1 : d.sum (fun _ p => p) = 1) : d.support.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  have := sum_one d hd1
  rw [h, Finset.sum_empty] at this
  norm_num at this

open Classical in
theorem collP_le (d : FDist) (hd0 : ∀ s, 0 ≤ d s) (hd1 : d.sum (fun _ p => p) = 1) :
    collP d ≤ (2 : ℝ) ^ (-minEnt d) := by
  have hS := support_nonempty d hd1
  have himg : d.support.image (fun _ => ([] : Str)) = {[]} := Finset.image_const hS _
  unfold minEnt avgMinEnt
  rw [himg, Finset.sum_singleton, Finset.image_id, neg_neg]
  set f : Str → ℝ := fun x => ∑ ω ∈ d.support.filter (fun ω => id ω = x ∧ ([] : Str) = []), d ω
    with hf
  have hfx : ∀ x ∈ d.support, f x = d x := by
    intro x hx
    simp only [hf]
    rw [Finset.sum_eq_single x]
    · intro ω hω hne
      rw [Finset.mem_filter] at hω
      exact absurd hω.2.1 hne
    · intro h
      exact absurd (Finset.mem_filter.mpr ⟨hx, by simp⟩) h
  have hM : ∀ x ∈ d.support, d x ≤ fmax d.support f := by
    intro x hx
    unfold fmax; rw [dif_pos hS, ← hfx x hx]
    exact Finset.le_sup' f hx
  obtain ⟨x0, hx0⟩ := hS
  have hpos : 0 < fmax d.support f := by
    have h0 : 0 < d x0 := lt_of_le_of_ne (hd0 x0) (Ne.symm (Finsupp.mem_support_iff.mp hx0))
    exact lt_of_lt_of_le h0 (hM x0 hx0)
  rw [Real.rpow_logb (by norm_num) (by norm_num) hpos]
  calc collP d = ∑ x ∈ d.support, d x ^ 2 := rfl
    _ ≤ ∑ x ∈ d.support, d x * fmax d.support f :=
        Finset.sum_le_sum (fun x hx => by
          rw [sq]; exact mul_le_mul_of_nonneg_left (hM x hx) (hd0 x))
    _ = fmax d.support f := by rw [← Finset.sum_mul, sum_one d hd1, one_mul]

theorem negl_two_pow (c : ℝ) (hc : 0 < c) :
    QAdvFew.PoQOracle.Negligible (fun lam : ℕ => (2 : ℝ) ^ (-(lam : ℝ) ^ c) / 2) := by
  refine ⟨fun n => by positivity, fun c' hc' => ?_⟩
  have h1 := (isLittleO_log_rpow_atTop hc).bound (show 0 < Real.log 2 / c' by positivity)
  have h2 := tendsto_natCast_atTop_atTop.eventually h1
  filter_upwards [h2, Filter.eventually_ge_atTop 1] with n hn hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1'
  have hpow : 0 < (n : ℝ) ^ c := Real.rpow_pos_of_pos (by linarith) c
  rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg hpow.le] at hn
  have key : c' * Real.log n ≤ Real.log 2 * (n : ℝ) ^ c := by
    have := mul_le_mul_of_nonneg_left hn hc'.le
    rw [show c' * (Real.log 2 / c' * (n : ℝ) ^ c) = Real.log 2 * (n : ℝ) ^ c by
      field_simp] at this
    exact this
  have hA : (2 : ℝ) ^ (-(n : ℝ) ^ c) ≤ (n : ℝ) ^ (-c') := by
    rw [Real.rpow_def_of_pos (show (0:ℝ) < 2 by norm_num) (-(n : ℝ) ^ c),
      Real.rpow_def_of_pos (show (0:ℝ) < n by linarith) (-c')]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hB : 0 ≤ (2 : ℝ) ^ (-(n : ℝ) ^ c) := by positivity
  linarith

end L8

open L8

/-- **Lemma 8 (Trivial success in the point-function experiment)** (arXiv:2608.18841v2, Lemma 8,
pp. 53–54). -/
theorem solution (G : GateSet) (CP : UPOScheme) (hCP : CP.Valid) (lin sz : ℕ → ℕ)
    (pt : Str → BCirc) (hpt : PointBuilder.Valid pt lin sz) (Ds : QAlg G) (hDs : SamplesX Ds lin) :
    (∀ lam, pTrivPF CP pt Ds lam = 1 / 2 + collP (Ds.outDist noO (unary lam)) / 2 ∧
      1 / 2 + collP (Ds.outDist noO (unary lam)) / 2 ≤
        1 / 2 + (2 : ℝ) ^ (-minEnt (Ds.outDist noO (unary lam))) / 2) ∧
    ∀ c : ℝ, 0 < c → (∀ lam : ℕ, (lam : ℝ) ^ c ≤ minEnt (Ds.outDist noO (unary lam))) →
      IsNegl fun lam => pTrivPF CP pt Ds lam - 1 / 2 := by
  have hcp : ∀ lam, collP (Ds.outDist noO (unary lam)) ≤
      (2 : ℝ) ^ (-minEnt (Ds.outDist noO (unary lam))) :=
    fun lam => collP_le _ (outDist_nonneg Ds _) (outDist_sum Ds _)
  refine ⟨fun lam => ⟨pTriv_eq CP hCP pt Ds lam, by linarith [hcp lam]⟩, fun c hc hent => ?_⟩
  refine ⟨fun lam => (2 : ℝ) ^ (-(lam : ℝ) ^ c) / 2, negl_two_pow c hc, fun lam => ?_⟩
  show |pTrivPF CP pt Ds lam - 1 / 2| ≤ (2 : ℝ) ^ (-(lam : ℝ) ^ c) / 2
  rw [pTriv_eq CP hCP pt Ds lam]
  have h0 : 0 ≤ collP (Ds.outDist noO (unary lam)) :=
    Finset.sum_nonneg (fun s _ => sq_nonneg _)
  have h1 : (2 : ℝ) ^ (-minEnt (Ds.outDist noO (unary lam))) ≤ (2 : ℝ) ^ (-(lam : ℝ) ^ c) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hent lam])
  rw [abs_of_nonneg (by linarith)]
  linarith [hcp lam]
