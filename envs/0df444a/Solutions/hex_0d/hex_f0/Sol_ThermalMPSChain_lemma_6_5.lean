-- Prove2me | solution 1 for ThermalMPSChain.lemma_6_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:41:15.747589+00:00
-- url     : https://prove2.me/submissions/de58af1c-1576-4ac6-a234-b7e25fb77127

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_7c.hex_34.Def_ThermalMPSChain_Stabilizer
import Theorems.hex_17.hex_9f.Thm_ThermalMPSChain_lemma_6_4
set_option autoImplicit false

open scoped BigOperators Matrix Nat

open ThermalMPSChain
open Classical

namespace L65Aux

/-- single-qubit Pauli product: `σ_a σ_b = pph a b • σ_{pmul a b}` -/
def pmul : Fin 4 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

noncomputable def pph : Fin 4 → Fin 4 → ℂ :=
  ![![1, 1, 1, 1], ![1, 1, Complex.I, -Complex.I], ![1, -Complex.I, 1, Complex.I],
    ![1, Complex.I, -Complex.I, 1]]

lemma pauli_mul (a b : Fin 4) : pauli a * pauli b = pph a b • pauli (pmul a b) := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, pmul, pph, Matrix.mul_apply, Fin.sum_univ_two]

lemma pph_norm (a b : Fin 4) : ‖pph a b‖ = 1 := by
  fin_cases a <;> fin_cases b <;> simp [pph]

lemma pmul_zero_zero : pmul 0 0 = 0 := by decide

lemma pauli_herm (a : Fin 4) : (pauli a)ᴴ = pauli a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauli]

section nq

variable {m : ℕ}

def pm (P Q : Fin m → Fin 4) : Fin m → Fin 4 := fun i => pmul (P i) (Q i)

noncomputable def ph (P Q : Fin m → Fin 4) : ℂ := ∏ i, pph (P i) (Q i)

lemma ps_mul (P Q : Fin m → Fin 4) :
    pauliString P * pauliString Q = ph P Q • pauliString (pm P Q) := by
  ext x y
  simp only [Matrix.mul_apply, pauliString, Matrix.smul_apply, smul_eq_mul, ph, pm]
  have h1 : ∀ z : Fin m → Fin 2, (∏ i, pauli (P i) (x i) (z i)) * (∏ i, pauli (Q i) (z i) (y i)) =
      ∏ i, (pauli (P i) (x i) (z i) * pauli (Q i) (z i) (y i)) :=
    fun z => (Finset.prod_mul_distrib).symm
  simp only [h1]
  rw [← Fintype.prod_sum (fun i c => pauli (P i) (x i) c * pauli (Q i) c (y i))]
  have h2 : ∀ i, ∑ c, pauli (P i) (x i) c * pauli (Q i) c (y i) =
      pph (P i) (Q i) * pauli (pmul (P i) (Q i)) (x i) (y i) := by
    intro i
    have := congrFun (congrFun (pauli_mul (P i) (Q i)) (x i)) (y i)
    rw [Matrix.mul_apply] at this
    rw [this]
    simp
  simp only [h2]
  rw [Finset.prod_mul_distrib]

lemma ps_herm (P : Fin m → Fin 4) : (pauliString P)ᴴ = pauliString P := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauliString]
  rw [star_prod]
  apply Finset.prod_congr rfl
  intro i _
  have := congrFun (congrFun (pauli_herm (P i)) (x i)) (y i)
  rw [Matrix.conjTranspose_apply] at this
  exact this

lemma ps_zero : pauliString (0 : Fin m → Fin 4) = 1 := by
  ext x y
  simp only [pauliString, Pi.zero_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl]
    apply Finset.prod_eq_one
    intro i _
    have : pauli 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [pauli]
    rw [this, Matrix.one_apply_eq]
  · rw [if_neg hxy]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have : pauli 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [pauli]
    rw [this, Matrix.one_apply_ne hi]

lemma ph_norm (P Q : Fin m → Fin 4) : ‖ph P Q‖ = 1 := by
  unfold ph
  rw [norm_prod]
  simp [pph_norm]

lemma supp_pm {P Q : Fin m → Fin 4} {ℓ k : ℕ} (hP : PauliSupportedIn P ℓ)
    (hQ : PauliSupportedIn Q k) : PauliSupportedIn (pm P Q) (max ℓ k) := by
  intro i hi
  simp only [pm]
  rw [hP i (le_trans (le_max_left _ _) hi), hQ i (le_trans (le_max_right _ _) hi)]
  decide

lemma supp_mono {P : Fin m → Fin 4} {ℓ k : ℕ} (hP : PauliSupportedIn P ℓ) (h : ℓ ≤ k) :
    PauliSupportedIn P k := fun i hi => hP i (le_trans h hi)

lemma supp_min {P : Fin m → Fin 4} {ℓ : ℕ} (hP : PauliSupportedIn P ℓ) :
    PauliSupportedIn P (min m ℓ) := by
  intro i hi
  rcases le_total m ℓ with h | h
  · rw [min_eq_left h] at hi; exact absurd i.isLt (by omega)
  · rw [min_eq_right h] at hi; exact hP i hi

lemma supp_zero (k : ℕ) : PauliSupportedIn (0 : Fin m → Fin 4) k := fun _ _ => rfl

end nq

section rep

variable (n : ℕ) (δ : ℝ) (cond : Prop)

/-- the target shape: a nonnegative combination of pinned terms with the required bounds -/
def Rep (X : Op (n + 1)) : Prop :=
  ∃ (N : ℕ) (w : Fin N → ℝ) (s : Fin N → Fin 6) (b : Fin N → ℕ) (B : Fin N → Fin n → Fin 4)
    (cj : Fin N → ℝ),
    (∀ j, 0 ≤ w j) ∧ (∀ j, b j ≤ n + 1) ∧ (cond → ∀ j, 1 ≤ b j) ∧
    (∀ j, ∀ i : Fin n, b j ≤ i.val + 1 → B j i = 0) ∧ (∀ j, |cj j| ≤ δ ^ ((b j : ℤ) - 1)) ∧
    X = ∑ j, (w j : ℂ) • pinFirst (s j) (1 + (cj j : ℂ) • pauliString (B j))

variable {n δ cond}

lemma rep_zero : Rep n δ cond 0 :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0,
    fun _ j => j.elim0, fun j => j.elim0, fun j => j.elim0, by simp⟩

lemma rep_add {X Y : Op (n + 1)} (hX : Rep n δ cond X) (hY : Rep n δ cond Y) :
    Rep n δ cond (X + Y) := by
  obtain ⟨N1, w1, s1, b1, B1, c1, hw1, hb1, hc1, hB1, hcj1, rfl⟩ := hX
  obtain ⟨N2, w2, s2, b2, B2, c2, hw2, hb2, hc2, hB2, hcj2, rfl⟩ := hY
  refine ⟨N1 + N2, Fin.append w1 w2, Fin.append s1 s2, Fin.append b1 b2, Fin.append B1 B2,
    Fin.append c1 c2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [Fin.append_left] using hw1 i
    · simpa [Fin.append_right] using hw2 i
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [Fin.append_left] using hb1 i
    · simpa [Fin.append_right] using hb2 i
  · intro hc j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [Fin.append_left] using hc1 hc i
    · simpa [Fin.append_right] using hc2 hc i
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [Fin.append_left] using hB1 i
    · simpa [Fin.append_right] using hB2 i
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [Fin.append_left] using hcj1 i
    · simpa [Fin.append_right] using hcj2 i
  · rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]

lemma rep_smul {X : Op (n + 1)} (c : ℝ) (hc : 0 ≤ c) (hX : Rep n δ cond X) :
    Rep n δ cond ((c : ℂ) • X) := by
  obtain ⟨N, w, s, b, B, cj, hw, hb, hcb, hB, hcj, rfl⟩ := hX
  refine ⟨N, fun j => c * w j, s, b, B, cj, fun j => mul_nonneg hc (hw j), hb, hcb, hB, hcj, ?_⟩
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul]
  push_cast
  rfl

lemma rep_sum {ι : Type} (t : Finset ι) (X : ι → Op (n + 1)) (h : ∀ i ∈ t, Rep n δ cond (X i)) :
    Rep n δ cond (∑ i ∈ t, X i) := by
  induction t using Finset.induction_on with
  | empty => simpa using (rep_zero (n := n) (δ := δ) (cond := cond))
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact rep_add (h a (Finset.mem_insert_self _ _))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- identity on the first qubit tensored with `B` -/
lemma pin01 (B : Op n) (x y : Config (n + 1)) :
    pinFirst 0 B x y + pinFirst 1 B x y = (if x 0 = y 0 then 1 else 0) * B (Fin.tail x) (Fin.tail y) := by
  simp only [pinFirst]
  have hx : x 0 = 0 ∨ x 0 = 1 := by
    rcases Fin.exists_fin_two.mp ⟨x 0, rfl⟩ with h | h <;> simp [h]
  have hy : y 0 = 0 ∨ y 0 = 1 := by
    rcases Fin.exists_fin_two.mp ⟨y 0, rfl⟩ with h | h <;> simp [h]
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy, stabVec]

lemma one_split (x y : Config (n + 1)) :
    (1 : Op (n + 1)) x y = (if x 0 = y 0 then 1 else 0) * (1 : Op n) (Fin.tail x) (Fin.tail y) := by
  simp only [Matrix.one_apply]
  by_cases h0 : x 0 = y 0
  · by_cases ht : Fin.tail x = Fin.tail y
    · have hxy : x = y := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact h0
        · exact congrFun ht j
      simp [hxy]
    · have hxy : x ≠ y := fun hxy => ht (by rw [hxy])
      simp [hxy, ht]
  · have hxy : x ≠ y := fun hxy => h0 (by rw [hxy])
    simp [hxy, h0]

lemma term_rep (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 7) (Q : Fin (n + 1) → Fin 4) (b : ℕ)
    (hQ : PauliSupportedIn Q b) (hb : b ≤ n + 1) (hcb : cond → 1 ≤ b) (r : ℝ)
    (hr : |7 * r| ≤ δ ^ ((b : ℤ) - 1)) :
    Rep n δ cond (((1 / 7 : ℝ) : ℂ) • (1 + ((7 * r : ℝ) : ℂ) • pauliString Q)) := by
  by_cases hb0 : b = 0
  · have hQ0 : Q = 0 := funext (fun i => hQ i (by omega))
    refine ⟨2, fun _ => 1 / 7, ![0, 1], fun _ => b, fun _ => 0, fun _ => 7 * r,
      fun _ => by norm_num, fun _ => hb, fun hc _ => hcb hc, fun _ _ _ => rfl, fun _ => hr, ?_⟩
    rw [hQ0]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      ps_zero]
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← mul_add, pin01]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [one_split x y]
    ring
  · have h1 : |7 * r| ≤ 1 := by
      refine le_trans hr ?_
      have : (0 : ℤ) ≤ (b : ℤ) - 1 := by omega
      calc δ ^ ((b : ℤ) - 1) = δ ^ (((b - 1 : ℕ)) : ℤ) := by
            congr 1; push_cast [show 1 ≤ b by omega]; ring
        _ = δ ^ (b - 1) := zpow_natCast δ (b - 1)
        _ ≤ 1 := pow_le_one₀ hδ0.le (by linarith)
    obtain ⟨sp, sm, cp, cm, -, -, -, hcp, hcm, heq⟩ := ThermalMPSChain.lemma_6_4 n (7 * r) h1 Q
    refine ⟨2, fun _ => 1 / 7, ![sp, sm], fun _ => b, fun _ => Fin.tail Q, ![cp, cm],
      fun _ => by norm_num, fun _ => hb, fun hc _ => hcb hc, ?_, ?_, ?_⟩
    · intro j i hi
      exact hQ i.succ (by simp; omega)
    · intro j
      fin_cases j
      · simp; rw [hcp]; exact hr
      · simp; rw [hcm]; exact hr
    · rw [heq, Fin.sum_univ_two, smul_add]
      simp

end rep

section expand

variable {m : ℕ}

def coefB (β : ℂ) (t : Bool) : ℂ := if t then β else 1

def strB (R : Fin m → Fin 4) (t : Bool) : Fin m → Fin 4 := if t then R else 0

lemma hfac (β : ℂ) (R : Fin m → Fin 4) :
    1 + β • pauliString R = ∑ t : Bool, coefB β t • pauliString (strB R t) := by
  rw [Fintype.sum_bool]
  simp [coefB, strB, ps_zero, add_comm]

lemma triple (a b d : ℂ) (X Y W : Fin m → Fin 4) :
    (a • pauliString X) * (b • pauliString Y) * (d • pauliString W) =
      (a * b * d * ph X Y * ph (pm X Y) W) • pauliString (pm (pm X Y) W) := by
  rw [smul_mul_smul_comm, ps_mul, smul_smul, smul_mul_smul_comm, ps_mul, smul_smul]
  congr 1
  ring

/-- the coefficient and the string of the term labelled by `t` -/
noncomputable def kap (z c z' : ℂ) (P A P' : Fin m → Fin 4) (t : Bool × Bool × Bool) : ℂ :=
  coefB z t.1 * coefB c t.2.1 * coefB z' t.2.2 * ph (strB P t.1) (strB A t.2.1) *
    ph (pm (strB P t.1) (strB A t.2.1)) (strB P' t.2.2)

def Qs (P A P' : Fin m → Fin 4) (t : Bool × Bool × Bool) : Fin m → Fin 4 :=
  pm (pm (strB P t.1) (strB A t.2.1)) (strB P' t.2.2)

lemma expand3 (z c z' : ℂ) (P A P' : Fin m → Fin 4) :
    (1 + z • pauliString P) * (1 + c • pauliString A) * (1 + z' • pauliString P') =
      ∑ t : Bool × Bool × Bool, kap z c z' P A P' t • pauliString (Qs P A P' t) := by
  rw [hfac z P, hfac c A, hfac z' P']
  simp only [Fintype.sum_bool, Fintype.sum_prod_type]
  simp only [add_mul, mul_add, triple, kap, Qs]
  abel

lemma kap_fff (z c z' : ℂ) (P A P' : Fin m → Fin 4) :
    kap z c z' P A P' (false, false, false) = 1 := by
  simp [kap, coefB, strB, ph, pm, pph, pmul]

lemma Qs_fff (P A P' : Fin m → Fin 4) : Qs P A P' (false, false, false) = 0 := by
  funext i
  simp [Qs, strB, pm, pmul]

end expand

section core

variable {n : ℕ} {δ : ℝ}

lemma zpow_bound (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 7) {b e : ℕ} (hbe : b ≤ e) :
    7 * δ ^ e ≤ δ ^ ((b : ℤ) - 1) := by
  rw [zpow_sub_one₀ hδ0.ne', zpow_natCast]
  have h7 : 7 ≤ δ⁻¹ := by
    have := one_div_le_one_div_of_le hδ0 hδ1
    simpa using this
  have hpow : δ ^ e ≤ δ ^ b := pow_le_pow_of_le_one hδ0.le (by linarith) hbe
  calc 7 * δ ^ e ≤ 7 * δ ^ b := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ ≤ δ⁻¹ * δ ^ b := mul_le_mul_of_nonneg_right h7 (by positivity)
    _ = δ ^ b * δ⁻¹ := mul_comm _ _

lemma coefB_norm {β : ℂ} {k : ℕ} (hβ : ‖β‖ ≤ δ ^ k) (t : Bool) :
    ‖coefB β t‖ ≤ δ ^ (if t then k else 0) := by
  cases t <;> simp [coefB, hβ]

lemma strB_supp {m : ℕ} {R : Fin m → Fin 4} {k : ℕ} (hR : PauliSupportedIn R k) (t : Bool) :
    PauliSupportedIn (strB R t) (if t then k else 0) := by
  cases t
  · exact supp_zero 0
  · exact hR

lemma kap_norm {m : ℕ} {z c z' : ℂ} {ℓ a ℓ' : ℕ} (hz : ‖z‖ ≤ δ ^ ℓ) (hc : ‖c‖ ≤ δ ^ a)
    (hz' : ‖z'‖ ≤ δ ^ ℓ') (hδ : 0 ≤ δ) (P A P' : Fin m → Fin 4) (t : Bool × Bool × Bool) :
    ‖kap z c z' P A P' t‖ ≤
      δ ^ ((if t.1 then ℓ else 0) + (if t.2.1 then a else 0) + (if t.2.2 then ℓ' else 0)) := by
  unfold kap
  rw [norm_mul, norm_mul, norm_mul, norm_mul, ph_norm, ph_norm, mul_one, mul_one, pow_add,
    pow_add]
  have h1 := coefB_norm hz t.1
  have h2 := coefB_norm hc t.2.1
  have h3 := coefB_norm hz' t.2.2
  apply mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3 (norm_nonneg _)
    (by positivity)

lemma core (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 7) (ℓ ℓ' a : ℕ) (ha1 : 1 ≤ a) (ha : a ≤ n + 1)
    (P P' A : Fin (n + 1) → Fin 4) (hP : PauliSupportedIn P ℓ) (hP' : PauliSupportedIn P' ℓ')
    (hA : PauliSupportedIn A a) (z z' : ℂ) (hz : ‖z‖ ≤ δ ^ ℓ) (hz' : ‖z'‖ ≤ δ ^ ℓ') (c : ℝ)
    (hc : |c| ≤ δ ^ a) :
    Rep n δ (1 ≤ ℓ ∧ 1 ≤ ℓ') ((1 / 2 : ℂ) •
      ((1 + z • pauliString P) * (1 + (c : ℂ) • pauliString A) * (1 + z' • pauliString P')ᴴ +
        (1 + z' • pauliString P') * (1 + (c : ℂ) • pauliString A) *
          (1 + z • pauliString P)ᴴ)) := by
  have hct : ∀ (β : ℂ) (R : Fin (n + 1) → Fin 4),
      (1 + β • pauliString R)ᴴ = 1 + star β • pauliString R := by
    intro β R
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, ps_herm]
  have hY : (1 + (c : ℂ) • pauliString A)ᴴ = 1 + (c : ℂ) • pauliString A := by
    rw [hct, show star (c : ℂ) = (c : ℂ) from Complex.conj_ofReal c]
  set M := (1 + z • pauliString P) * (1 + (c : ℂ) • pauliString A) *
    (1 + z' • pauliString P')ᴴ with hM
  have hM2 : (1 + z' • pauliString P') * (1 + (c : ℂ) • pauliString A) *
      (1 + z • pauliString P)ᴴ = Mᴴ := by
    rw [hM, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hY, mul_assoc]
  have hLHS : (1 / 2 : ℂ) • (M + Mᴴ) = ∑ t : Bool × Bool × Bool,
      (((kap z (c : ℂ) (star z') P A P' t).re : ℝ) : ℂ) • pauliString (Qs P A P' t) := by
    rw [hM, hct z' P', expand3, Matrix.conjTranspose_sum]
    simp only [Matrix.conjTranspose_smul, ps_herm]
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [← add_smul, smul_smul]
    congr 1
    apply Complex.ext
    · simp
      ring
    · simp
  rw [hM2, hLHS]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (false, false, false))]
  rw [kap_fff, Qs_fff, ps_zero]
  set E := (Finset.univ : Finset (Bool × Bool × Bool)).erase (false, false, false) with hEdef
  have hE : E.card = 7 := by
    rw [hEdef, Finset.card_erase_of_mem (Finset.mem_univ _)]
    rfl
  have hsum : ((((1 : ℂ).re : ℝ)) : ℂ) • (1 : Op (n + 1)) + ∑ t ∈ E,
      (((kap z (c : ℂ) (star z') P A P' t).re : ℝ) : ℂ) • pauliString (Qs P A P' t) =
      ∑ t ∈ E, (((1 / 7 : ℝ)) : ℂ) • (1 + (((7 * (kap z (c : ℂ) (star z') P A P' t).re : ℝ)) : ℂ) •
        pauliString (Qs P A P' t)) := by
    simp only [smul_add, Finset.sum_add_distrib, smul_smul, Finset.sum_const, hE]
    congr 1
    · rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      norm_num
    · apply Finset.sum_congr rfl
      intro t _
      congr 1
      push_cast
      ring
  rw [hsum]
  apply rep_sum
  intro t ht
  have hne : t ≠ (false, false, false) := Finset.ne_of_mem_erase ht
  set e := (if t.1 then ℓ else 0) + (if t.2.1 then a else 0) + (if t.2.2 then ℓ' else 0) with he
  set mx := max (max (if t.1 then ℓ else 0) (if t.2.1 then a else 0)) (if t.2.2 then ℓ' else 0)
    with hmx
  have hsupp : PauliSupportedIn (Qs P A P' t) (min (n + 1) mx) :=
    supp_min (supp_pm (supp_pm (strB_supp hP t.1) (strB_supp hA t.2.1)) (strB_supp hP' t.2.2))
  have hle : min (n + 1) mx ≤ e := by
    have : mx ≤ e := by
      simp only [hmx, he]
      omega
    exact le_trans (min_le_right _ _) this
  apply term_rep hδ0 hδ1 (Qs P A P' t) (min (n + 1) mx) hsupp (min_le_left _ _)
  · rintro ⟨h1, h2⟩
    obtain ⟨t1, t2, t3⟩ := t
    cases t1 <;> cases t2 <;> cases t3 <;> simp_all [hmx] <;> omega
  · have hk := kap_norm hz (show ‖(c : ℂ)‖ ≤ δ ^ a by rw [Complex.norm_real, Real.norm_eq_abs]; exact hc)
      (show ‖star z'‖ ≤ δ ^ ℓ' by rw [norm_star]; exact hz') hδ0.le P A P' t
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7)]
    calc 7 * |(kap z (c : ℂ) (star z') P A P' t).re| ≤ 7 * δ ^ e := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact le_trans (Complex.abs_re_le_norm _) hk
      _ ≤ δ ^ (((min (n + 1) mx : ℕ)) - 1 : ℤ) := zpow_bound hδ0 hδ1 hle

end core

end L65Aux

/-- **Lemma 6.5.** arXiv:2602.13386v2, Lemma 6.5, p. 16.

On a chain of `n + 1` qubits, let `0 < δ ≤ 1/7`, `ℓ, ℓ' ≥ 0`, `a ∈ {0, …, n+1}`, let
`P, P', A` be Pauli strings supported in `[ℓ]`, `[ℓ']`, `[a]` (`[0] = ∅`), `z, z'` complex with
`|z| ≤ δ^ℓ`, `|z'| ≤ δ^{ℓ'}`, and `c ∈ [-δ^a, δ^a]`. Then
`½[(I + zP)(I + cA)(I + z'P')† + (I + z'P')(I + cA)(I + zP)†] = ∑_{j=1}^N w_j |s_j⟩⟨s_j| ⊗ (I + c_j B_j)`
for some `N`, weights `w_j ≥ 0`, single-qubit stabilizer states `|s_j⟩`, integers
`b_j ∈ {0, …, n+1}`, Pauli strings `B_j` on qubits `2, …, n+1` supported in `[2, b_j]`, and reals
`c_j` with `|c_j| ≤ δ^{b_j - 1}` (an integer power: `δ^{-1}` when `b_j = 0`). Moreover, when
`ℓ, ℓ' ≥ 1` the `b_j` can be taken `≥ 1`.

**Formalization Note.** `B_j : Fin n → Fin 4` labels qubits `2, …, n+1` (index `i` is qubit
`i + 2`); "supported in `[2, b_j]`" is `B_j i = 0` whenever `b_j ≤ i + 1`. The last clause
(`b_j ≥ 1` when `ℓ, ℓ' ≥ 1`) is the form used by Lemma 6.6 and Theorem 6.3; it fails at
`ℓ = ℓ' = 0`, where `b_j = 0` is needed. -/
theorem solution (n : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 7) (ℓ ℓ' a : ℕ)
    (ha : a ≤ n + 1)
    (P P' A : Fin (n + 1) → Fin 4) (hP : PauliSupportedIn P ℓ) (hP' : PauliSupportedIn P' ℓ')
    (hA : PauliSupportedIn A a) (z z' : ℂ) (hz : ‖z‖ ≤ δ ^ ℓ) (hz' : ‖z'‖ ≤ δ ^ ℓ') (c : ℝ)
    (hc : |c| ≤ δ ^ a) :
    ∃ (N : ℕ) (w : Fin N → ℝ) (s : Fin N → Fin 6) (b : Fin N → ℕ) (B : Fin N → Fin n → Fin 4)
      (cj : Fin N → ℝ),
      (∀ j, 0 ≤ w j) ∧ (∀ j, b j ≤ n + 1) ∧ (1 ≤ ℓ → 1 ≤ ℓ' → ∀ j, 1 ≤ b j) ∧
      (∀ j, ∀ i : Fin n, b j ≤ i.val + 1 → B j i = 0) ∧ (∀ j, |cj j| ≤ δ ^ ((b j : ℤ) - 1)) ∧
      (1 / 2 : ℂ) •
          ((1 + z • pauliString P) * (1 + (c : ℂ) • pauliString A) *
              (1 + z' • pauliString P')ᴴ +
            (1 + z' • pauliString P') * (1 + (c : ℂ) • pauliString A) *
              (1 + z • pauliString P)ᴴ) =
        ∑ j, (w j : ℂ) • pinFirst (s j) (1 + (cj j : ℂ) • pauliString (B j)) := by
  have hrep : L65Aux.Rep n δ (1 ≤ ℓ ∧ 1 ≤ ℓ') ((1 / 2 : ℂ) •
      ((1 + z • pauliString P) * (1 + (c : ℂ) • pauliString A) * (1 + z' • pauliString P')ᴴ +
        (1 + z' • pauliString P') * (1 + (c : ℂ) • pauliString A) *
          (1 + z • pauliString P)ᴴ)) := by
    by_cases ha0 : a = 0
    · have hA0 : A = 0 := funext (fun i => hA i (by omega))
      have hc1 : 0 ≤ 1 + c := by
        have h1 : |c| ≤ 1 := by simpa [ha0] using hc
        linarith [neg_abs_le c]
      have hcore := L65Aux.core hδ0 hδ1 ℓ ℓ' 1 le_rfl (by omega) P P' A hP hP'
        (by rw [hA0]; exact L65Aux.supp_zero 1) z z' hz hz' 0 (by simp; positivity)
      have heq : (1 / 2 : ℂ) •
          ((1 + z • pauliString P) * (1 + (c : ℂ) • pauliString A) * (1 + z' • pauliString P')ᴴ +
            (1 + z' • pauliString P') * (1 + (c : ℂ) • pauliString A) *
              (1 + z • pauliString P)ᴴ) =
          ((1 + c : ℝ) : ℂ) • ((1 / 2 : ℂ) •
          ((1 + z • pauliString P) * (1 + ((0 : ℝ) : ℂ) • pauliString A) *
              (1 + z' • pauliString P')ᴴ +
            (1 + z' • pauliString P') * (1 + ((0 : ℝ) : ℂ) • pauliString A) *
              (1 + z • pauliString P)ᴴ)) := by
        rw [hA0, L65Aux.ps_zero]
        have h1 : (1 : Op (n + 1)) + (c : ℂ) • (1 : Op (n + 1)) =
            ((1 + c : ℝ) : ℂ) • (1 : Op (n + 1)) := by
          push_cast
          rw [add_smul, one_smul]
        rw [h1]
        rw [show ((0 : ℝ) : ℂ) = 0 from Complex.ofReal_zero, zero_smul, add_zero, mul_one, mul_one]
        rw [mul_smul_comm, mul_one, smul_mul_assoc, mul_smul_comm, mul_one, smul_mul_assoc,
          ← smul_add, smul_comm]
      rw [heq]
      exact L65Aux.rep_smul _ hc1 hcore
    · exact L65Aux.core hδ0 hδ1 ℓ ℓ' a (by omega) ha P P' A hP hP' hA z z' hz hz' c hc
  obtain ⟨N, w, s, b, B, cj, hw, hb, hcb, hB, hcj, heq⟩ := hrep
  exact ⟨N, w, s, b, B, cj, hw, hb, fun h1 h2 => hcb ⟨h1, h2⟩, hB, hcj, heq⟩
