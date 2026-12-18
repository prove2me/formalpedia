-- Prove2me | solution 1 for SwapSchur.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:51:17.872262+00:00
-- url     : https://prove2.me/submissions/d41a3e70-e1e2-4f5c-ac47-ea6aafa3e665

import Mathlib
import Definitions.hex_e2.hex_86.Def_SwapSchur_Basic

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

open scoped Matrix BigOperators Kronecker ComplexOrder

open SwapSchur QAlgorithms.Schur

namespace W76

noncomputable section

section GroupAlgebra

variable {n : ℕ}

/-- convolution in the group algebra of `S_n` (functions on the group) -/
def cv (x y : Equiv.Perm (Fin n) → ℂ) : Equiv.Perm (Fin n) → ℂ :=
  fun z => ∑ w, x w * y (w⁻¹ * z)

/-- the basis element `δ_g` -/
def dl (g : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) → ℂ := fun z => if z = g then 1 else 0

lemma cv_assoc (x y z : Equiv.Perm (Fin n) → ℂ) : cv (cv x y) z = cv x (cv y z) := by
  funext t
  simp only [cv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Equiv.sum_comp (Equiv.mulLeft u)]
  apply Finset.sum_congr rfl
  intro v _
  simp only [Equiv.coe_mulLeft, mul_inv_rev, inv_mul_cancel_left, mul_assoc]

lemma cv_dl_left (g : Equiv.Perm (Fin n)) (x : Equiv.Perm (Fin n) → ℂ) :
    cv (dl g) x = fun z => x (g⁻¹ * z) := by
  funext z
  simp [cv, dl]

lemma cv_dl_right (g : Equiv.Perm (Fin n)) (x : Equiv.Perm (Fin n) → ℂ) :
    cv x (dl g) = fun z => x (z * g⁻¹) := by
  funext z
  simp only [cv, dl]
  rw [Finset.sum_eq_single (z * g⁻¹)]
  · simp
  · intro b _ hb
    have : b⁻¹ * z ≠ g := by
      intro h; apply hb; rw [← h]; group
    simp [this]
  · simp

lemma cv_dl_dl (g h : Equiv.Perm (Fin n)) : cv (dl g) (dl h) = dl (g * h) := by
  rw [cv_dl_left]
  funext z
  simp only [dl]
  have : (g⁻¹ * z = h) ↔ (z = g * h) := by
    constructor
    · intro hz; rw [← hz]; group
    · intro hz; rw [hz]; group
  simp only [this]

lemma cv_smul_left (c : ℂ) (x y : Equiv.Perm (Fin n) → ℂ) : cv (c • x) y = c • cv x y := by
  funext z; simp [cv, Finset.mul_sum, mul_assoc]

lemma cv_smul_right (c : ℂ) (x y : Equiv.Perm (Fin n) → ℂ) : cv x (c • y) = c • cv x y := by
  funext z; simp only [cv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro w _; ring

lemma decomp (x : Equiv.Perm (Fin n) → ℂ) : x = ∑ g, x g • dl g := by
  funext z; simp [dl, Finset.sum_apply]

lemma cv_sum_left {ι : Type*} (s : Finset ι) (u : ι → Equiv.Perm (Fin n) → ℂ)
    (y : Equiv.Perm (Fin n) → ℂ) : cv (∑ i ∈ s, u i) y = ∑ i ∈ s, cv (u i) y := by
  funext z; simp only [cv, Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]

lemma cv_sum_right {ι : Type*} (s : Finset ι) (u : ι → Equiv.Perm (Fin n) → ℂ)
    (x : Equiv.Perm (Fin n) → ℂ) : cv x (∑ i ∈ s, u i) = ∑ i ∈ s, cv x (u i) := by
  funext z; simp only [cv, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]

/-- matrix of right multiplication by `x` on the regular module -/
def Rm (x : Equiv.Perm (Fin n) → ℂ) : Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) ℂ :=
  Matrix.of fun g h => x (h⁻¹ * g)

lemma Rm_mul (x y : Equiv.Perm (Fin n) → ℂ) : Rm x * Rm y = Rm (cv y x) := by
  ext g h
  simp only [Rm, Matrix.mul_apply, Matrix.of_apply, cv]
  rw [← Equiv.sum_comp (Equiv.mulLeft h)]
  apply Finset.sum_congr rfl
  intro w _
  simp only [Equiv.coe_mulLeft, mul_inv_rev, inv_mul_cancel_left, mul_assoc]
  ring

lemma Rm_smul (c : ℂ) (x : Equiv.Perm (Fin n) → ℂ) : Rm (c • x) = c • Rm x := by
  ext g h; simp [Rm]

lemma Rm_trace (x : Equiv.Perm (Fin n) → ℂ) :
    (Rm x).trace = (Fintype.card (Equiv.Perm (Fin n)) : ℂ) * x 1 := by
  simp [Rm, Matrix.trace]

/-- the sign as a complex number -/
def sg (g : Equiv.Perm (Fin n)) : ℂ := ((Equiv.Perm.sign g : ℤˣ) : ℤ)

lemma sg_mul (g h : Equiv.Perm (Fin n)) : sg (g * h) = sg g * sg h := by
  simp [sg]

lemma sg_inv (g : Equiv.Perm (Fin n)) : sg g⁻¹ = sg g := by
  simp [sg]

end GroupAlgebra

section Young

variable {d n : ℕ} (lam : Partition d n)

def rw' (i : Fin n) : ℕ := ((cellNumbering lam).symm i).val.1
def cl (i : Fin n) : ℕ := ((cellNumbering lam).symm i).val.2

lemma mem_R (π : Equiv.Perm (Fin n)) :
    π ∈ rowPermutations lam ↔ ∀ i, rw' lam (π i) = rw' lam i := by
  simp [rowPermutations, rw']

lemma mem_C (π : Equiv.Perm (Fin n)) :
    π ∈ columnPermutations lam ↔ ∀ i, cl lam (π i) = cl lam i := by
  simp [columnPermutations, cl]

lemma R_mul {p p' : Equiv.Perm (Fin n)} (hp : p ∈ rowPermutations lam)
    (hp' : p' ∈ rowPermutations lam) : p * p' ∈ rowPermutations lam := by
  rw [mem_R] at *
  intro i; simp [hp, hp']

lemma R_inv {p : Equiv.Perm (Fin n)} (hp : p ∈ rowPermutations lam) :
    p⁻¹ ∈ rowPermutations lam := by
  rw [mem_R] at *
  intro i
  have := hp (p⁻¹ i)
  simp at this
  exact this.symm

lemma C_mul {p p' : Equiv.Perm (Fin n)} (hp : p ∈ columnPermutations lam)
    (hp' : p' ∈ columnPermutations lam) : p * p' ∈ columnPermutations lam := by
  rw [mem_C] at *
  intro i; simp [hp, hp']

lemma C_inv {p : Equiv.Perm (Fin n)} (hp : p ∈ columnPermutations lam) :
    p⁻¹ ∈ columnPermutations lam := by
  rw [mem_C] at *
  intro i
  have := hp (p⁻¹ i)
  simp at this
  exact this.symm

lemma R_inter_C {p : Equiv.Perm (Fin n)} (hR : p ∈ rowPermutations lam)
    (hC : p ∈ columnPermutations lam) : p = 1 := by
  rw [mem_R] at hR
  rw [mem_C] at hC
  ext i
  have h1 := hR i
  have h2 := hC i
  have : (cellNumbering lam).symm (p i) = (cellNumbering lam).symm i := by
    apply Subtype.ext
    exact Prod.ext h1 h2
  simpa using congrArg Fin.val ((cellNumbering lam).symm.injective this)

def aY : Equiv.Perm (Fin n) → ℂ := fun z => if z ∈ rowPermutations lam then 1 else 0
def bY : Equiv.Perm (Fin n) → ℂ := fun z => if z ∈ columnPermutations lam then sg z else 0
def eY : Equiv.Perm (Fin n) → ℂ := cv (aY lam) (bY lam)

lemma aY_cv_dl {p : Equiv.Perm (Fin n)} (hp : p ∈ rowPermutations lam) :
    cv (aY lam) (dl p) = aY lam := by
  rw [cv_dl_right]
  funext z
  simp only [aY]
  have : z * p⁻¹ ∈ rowPermutations lam ↔ z ∈ rowPermutations lam := by
    constructor
    · intro h; have := R_mul lam h hp; simpa using this
    · intro h; exact R_mul lam h (R_inv lam hp)
  simp only [this]

lemma dl_cv_bY {q : Equiv.Perm (Fin n)} (hq : q ∈ columnPermutations lam) :
    cv (dl q) (bY lam) = sg q • bY lam := by
  rw [cv_dl_left]
  funext z
  simp only [bY, Pi.smul_apply, smul_eq_mul]
  have : q⁻¹ * z ∈ columnPermutations lam ↔ z ∈ columnPermutations lam := by
    constructor
    · intro h; have := C_mul lam hq h; simpa using this
    · intro h; exact C_mul lam (C_inv lam hq) h
  by_cases hz : z ∈ columnPermutations lam
  · rw [if_pos (this.mpr hz), if_pos hz, sg_mul, sg_inv]
  · rw [if_neg (fun h => hz (this.mp h)), if_neg hz, mul_zero]


lemma card_filter_cells (P : ℕ × ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun i : Fin n => P ((cellNumbering lam).symm i).val)).card =
      (lam.val.cells.filter P).card := by
  apply Finset.card_bij (fun i _ => ((cellNumbering lam).symm i).val)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_filter.mpr ⟨((cellNumbering lam).symm i).property, hi⟩
  · intro i _ j _ hij
    exact (cellNumbering lam).symm.injective (Subtype.ext hij)
  · intro c hc
    rw [Finset.mem_filter] at hc
    refine ⟨cellNumbering lam ⟨c, hc.1⟩, ?_, ?_⟩
    · simp [hc.2]
    · simp

lemma card_row (r : ℕ) :
    (Finset.univ.filter (fun i : Fin n => rw' lam i = r)).card = lam.val.rowLen r := by
  rw [YoungDiagram.rowLen_eq_card]
  exact card_filter_cells lam (fun c => c.1 = r)

lemma card_col (c : ℕ) :
    (Finset.univ.filter (fun i : Fin n => cl lam i = c)).card = lam.val.colLen c := by
  rw [YoungDiagram.colLen_eq_card]
  exact card_filter_cells lam (fun x => x.2 = c)

lemma comb (h : Equiv.Perm (Fin n))
    (hinj : ∀ i j, rw' lam i = rw' lam j → cl lam (h i) = cl lam (h j) → i = j) :
    ∃ p ∈ rowPermutations lam, ∃ q ∈ columnPermutations lam, h = q * p := by
  set μ := lam.val with hμ
  have hA : ∀ r, ∀ i, rw' lam i = r → cl lam (h i) < μ.rowLen r := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r IH =>
    intro i hi
    by_contra hcon
    push Not at hcon
    set c := cl lam (h i) with hc
    have hnot : (r, c) ∉ μ := by
      rw [YoungDiagram.mem_iff_lt_rowLen]; omega
    have hcol : μ.colLen c ≤ r := by
      by_contra h'
      push Not at h'
      exact hnot (YoungDiagram.mem_iff_lt_colLen.mpr h')
    set F := Finset.univ.filter (fun j : Fin n => cl lam (h j) = c) with hF
    have hFcard : F.card = μ.colLen c := by
      rw [← card_col lam c]
      apply Finset.card_bij (fun j _ => h j)
      · intro j hj
        simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj
      · intro j _ k _ hjk
        exact h.injective hjk
      · intro k hk
        refine ⟨h⁻¹ k, ?_, by simp⟩
        simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        simpa using hk
    have hinjF : Set.InjOn (rw' lam) F := by
      intro j hj k hk hjk
      simp only [hF, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj hk
      exact hinj j k hjk (by rw [hj, hk])
    have himg : insert r (Finset.range (μ.colLen c)) ⊆ F.image (rw' lam) := by
      intro r' hr'
      rw [Finset.mem_insert, Finset.mem_range] at hr'
      rcases hr' with rfl | hr'
      · exact Finset.mem_image.mpr ⟨i, by simp [hF, hc], hi⟩
      · have hc' : c < μ.rowLen r' :=
          YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hr')
        set Rw := Finset.univ.filter (fun j : Fin n => rw' lam j = r') with hRw
        have hsub : Rw.image (fun j => cl lam (h j)) ⊆ Finset.range (μ.rowLen r') := by
          intro x hx
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
          simp only [hRw, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr (IH r' (by omega) j hj)
        have hcard : (Rw.image (fun j => cl lam (h j))).card = μ.rowLen r' := by
          rw [Finset.card_image_of_injOn, hRw, card_row]
          intro j hj k hk hjk
          simp only [hRw, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj hk
          exact hinj j k (by rw [hj, hk]) hjk
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])
        have hmem : c ∈ Rw.image (fun j => cl lam (h j)) := by
          rw [heq]; exact Finset.mem_range.mpr hc'
        obtain ⟨j, hj, hjc⟩ := Finset.mem_image.mp hmem
        simp only [hRw, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_image.mpr ⟨j, by simp [hF, hjc], hj⟩
    have h1 := Finset.card_le_card himg
    rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_range,
      Finset.card_image_of_injOn hinjF, hFcard] at h1
    omega
  have hmem : ∀ i, (rw' lam i, cl lam (h i)) ∈ μ.cells := fun i =>
    YoungDiagram.mem_iff_lt_rowLen.mpr (hA _ i rfl)
  let pf : Fin n → Fin n := fun i => cellNumbering lam ⟨(rw' lam i, cl lam (h i)), hmem i⟩
  have hpf_inj : Function.Injective pf := by
    intro i j hij
    have h1 := (cellNumbering lam).injective hij
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h1
    exact hinj i j h1.1 h1.2
  have hpf_bij : Function.Bijective pf := Finite.injective_iff_bijective.mp hpf_inj
  let p := Equiv.ofBijective pf hpf_bij
  have hp_cell : ∀ i, (cellNumbering lam).symm (p i) = ⟨(rw' lam i, cl lam (h i)), hmem i⟩ := by
    intro i; simp [p, pf]
  have hp_rw : ∀ i, rw' lam (p i) = rw' lam i := by
    intro i; simp only [rw', hp_cell]
  have hp_cl : ∀ i, cl lam (p i) = cl lam (h i) := by
    intro i
    have := hp_cell i
    simp only [cl] at this ⊢
    rw [this]
  refine ⟨p, (mem_R lam p).mpr hp_rw, h * p⁻¹, (mem_C lam _).mpr ?_, by group⟩
  intro j
  have := hp_cl (p⁻¹ j)
  rw [show p (p⁻¹ j) = j from by simp] at this
  simp only [Equiv.Perm.mul_apply]
  exact this.symm

lemma dichotomy (g : Equiv.Perm (Fin n)) :
    (∃ p ∈ rowPermutations lam, ∃ q ∈ columnPermutations lam, g = p * q) ∨
      (∃ i j, i ≠ j ∧ rw' lam i = rw' lam j ∧ cl lam (g⁻¹ i) = cl lam (g⁻¹ j)) := by
  by_cases H : ∀ i j, rw' lam i = rw' lam j → cl lam (g⁻¹ i) = cl lam (g⁻¹ j) → i = j
  · left
    obtain ⟨p, hp, q, hq, hpq⟩ := comb lam g⁻¹ H
    refine ⟨p⁻¹, R_inv lam hp, q⁻¹, C_inv lam hq, ?_⟩
    rw [← inv_inv g, hpq, mul_inv_rev]
  · right
    push Not at H
    obtain ⟨i, j, h1, h2, h3⟩ := H
    exact ⟨i, j, h3, h1, h2⟩


lemma one_mem_R : (1 : Equiv.Perm (Fin n)) ∈ rowPermutations lam := by
  rw [mem_R]; simp

lemma one_mem_C : (1 : Equiv.Perm (Fin n)) ∈ columnPermutations lam := by
  rw [mem_C]; simp

lemma swap_mem_R {i j : Fin n} (h : rw' lam i = rw' lam j) :
    Equiv.swap i j ∈ rowPermutations lam := by
  rw [mem_R]
  intro k
  rcases eq_or_ne k i with rfl | hki
  · simp [h]
  rcases eq_or_ne k j with rfl | hkj
  · simp [h]
  · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]

lemma swap_mem_C {i j : Fin n} (h : cl lam i = cl lam j) :
    Equiv.swap i j ∈ columnPermutations lam := by
  rw [mem_C]
  intro k
  rcases eq_or_ne k i with rfl | hki
  · simp [h]
  rcases eq_or_ne k j with rfl | hkj
  · simp [h]
  · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]

lemma aby (g : Equiv.Perm (Fin n)) :
    ∃ c : ℂ, cv (cv (aY lam) (dl g)) (bY lam) = c • eY lam := by
  rcases dichotomy lam g with ⟨p, hp, q, hq, rfl⟩ | ⟨i, j, hij, hrw, hcl⟩
  · refine ⟨sg q, ?_⟩
    rw [← cv_dl_dl, ← cv_assoc, aY_cv_dl lam hp, cv_assoc, dl_cv_bY lam hq, cv_smul_right]
    rfl
  · refine ⟨0, ?_⟩
    have ht : Equiv.swap i j ∈ rowPermutations lam := swap_mem_R lam hrw
    have hne : g⁻¹ i ≠ g⁻¹ j := fun h => hij (g⁻¹.injective h)
    have ht' : Equiv.swap (g⁻¹ i) (g⁻¹ j) ∈ columnPermutations lam := swap_mem_C lam hcl
    have hsg : sg (Equiv.swap (g⁻¹ i) (g⁻¹ j)) = -1 := by
      rw [sg, Equiv.Perm.sign_swap hne]; simp
    have hcomm : Equiv.swap i j * g = g * Equiv.swap (g⁻¹ i) (g⁻¹ j) :=
      Equiv.swap_mul_eq_mul_swap g i j
    set X := cv (cv (aY lam) (dl g)) (bY lam) with hX
    have hXX : X = -X := by
      calc X = cv (cv (cv (aY lam) (dl (Equiv.swap i j))) (dl g)) (bY lam) := by
            rw [aY_cv_dl lam ht]
        _ = cv (cv (aY lam) (dl (g * Equiv.swap (g⁻¹ i) (g⁻¹ j)))) (bY lam) := by
          rw [cv_assoc (aY lam), cv_dl_dl, hcomm]
        _ = cv (cv (aY lam) (dl g)) (cv (dl (Equiv.swap (g⁻¹ i) (g⁻¹ j))) (bY lam)) := by
          rw [← cv_dl_dl, ← cv_assoc, cv_assoc]
        _ = -X := by rw [dl_cv_bY lam ht', cv_smul_right, hsg, neg_one_smul]
    have hX0 : X = 0 := by
      funext z
      have := congrFun hXX z
      simp only [Pi.neg_apply] at this
      simp only [Pi.zero_apply]
      linear_combination this / 2
    rw [hX0, zero_smul]

lemma abx (x : Equiv.Perm (Fin n) → ℂ) :
    ∃ c : ℂ, cv (cv (aY lam) x) (bY lam) = c • eY lam := by
  choose c hc using aby lam
  refine ⟨∑ g, x g * c g, ?_⟩
  conv_lhs => rw [decomp x]
  rw [cv_sum_right, cv_sum_left]
  simp_rw [cv_smul_right, cv_smul_left, hc, smul_smul, ← Finset.sum_smul]

lemma eY_one : eY lam 1 = 1 := by
  simp only [eY, cv, mul_one]
  rw [Finset.sum_eq_single 1]
  · simp [aY, bY, one_mem_R, one_mem_C, sg]
  · intro w _ hw
    simp only [aY, bY]
    by_cases hR : w ∈ rowPermutations lam
    · have hC : w⁻¹ ∉ columnPermutations lam := by
        intro hC
        exact hw (R_inter_C lam hR (by simpa using C_inv lam hC))
      simp [hR, hC]
    · simp [hR]
  · simp

lemma eY_sq : ∃ κ : ℂ, κ ≠ 0 ∧ cv (eY lam) (eY lam) = κ • eY lam := by
  obtain ⟨κ, hκ⟩ := abx lam (cv (bY lam) (aY lam))
  have hsq : cv (eY lam) (eY lam) = κ • eY lam := by
    rw [← hκ]
    show cv (cv (aY lam) (bY lam)) (cv (aY lam) (bY lam)) = _
    rw [cv_assoc (aY lam) (bY lam), ← cv_assoc (bY lam) (aY lam) (bY lam),
      ← cv_assoc (aY lam) (cv (bY lam) (aY lam)) (bY lam)]
  refine ⟨κ, ?_, hsq⟩
  intro h0
  have hnil : IsNilpotent (Rm (eY lam)) := by
    refine ⟨2, ?_⟩
    rw [sq, Rm_mul, hsq, h0, zero_smul]
    ext g h
    simp [Rm]
  have h1 := (Matrix.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  rw [Rm_trace, eY_one] at h1
  simp at h1

lemma eY_mid (g : Equiv.Perm (Fin n)) :
    ∃ c : ℂ, cv (eY lam) (cv (dl g) (eY lam)) = c • eY lam := by
  obtain ⟨c, hc⟩ := abx lam (cv (bY lam) (cv (dl g) (aY lam)))
  refine ⟨c, ?_⟩
  rw [← hc]
  show cv (cv (aY lam) (bY lam)) (cv (dl g) (cv (aY lam) (bY lam))) = _
  rw [← cv_assoc (dl g) (aY lam) (bY lam),
    ← cv_assoc (cv (aY lam) (bY lam)) (cv (dl g) (aY lam)) (bY lam),
    cv_assoc (aY lam) (bY lam) (cv (dl g) (aY lam))]

/-- the scalar with `e² = κ e` -/
def κY : ℂ := Classical.choose (eY_sq lam)

lemma κY_ne : κY lam ≠ 0 := (Classical.choose_spec (eY_sq lam)).1

lemma eY_sq' : cv (eY lam) (eY lam) = κY lam • eY lam := (Classical.choose_spec (eY_sq lam)).2

/-- the idempotent `f = e / κ` -/
def fY : Equiv.Perm (Fin n) → ℂ := (κY lam)⁻¹ • eY lam

lemma fY_idem : cv (fY lam) (fY lam) = fY lam := by
  simp only [fY]
  rw [cv_smul_left, cv_smul_right, eY_sq', smul_smul, smul_smul]
  congr 1
  field_simp [κY_ne lam]

lemma fY_one : fY lam 1 = (κY lam)⁻¹ := by
  simp [fY, eY_one]

lemma fY_one_ne : fY lam 1 ≠ 0 := by
  rw [fY_one]; exact inv_ne_zero (κY_ne lam)

lemma fY_mid (g : Equiv.Perm (Fin n)) :
    ∃ φ : ℂ, cv (fY lam) (cv (dl g) (fY lam)) = φ • fY lam := by
  obtain ⟨c, hc⟩ := eY_mid lam g
  refine ⟨(κY lam)⁻¹ * c, ?_⟩
  simp only [fY]
  rw [cv_smul_right, cv_smul_left, cv_smul_right, hc, smul_smul, smul_smul, smul_smul]
  congr 1
  ring

lemma lemI (g z : Equiv.Perm (Fin n)) :
    ∑ u, fY lam u * fY lam (g⁻¹ * (u⁻¹ * z)) = (fY lam g⁻¹ / fY lam 1) * fY lam z := by
  obtain ⟨φ, hφ⟩ := fY_mid lam g
  have h1 : ∀ z, ∑ u, fY lam u * fY lam (g⁻¹ * (u⁻¹ * z)) = φ * fY lam z := by
    intro z
    have := congrFun hφ z
    rw [cv_dl_left] at this
    simpa [cv] using this
  have h2 : ∑ u, fY lam u * fY lam (g⁻¹ * (u⁻¹ * 1)) = fY lam g⁻¹ := by
    conv_rhs => rw [← fY_idem lam]
    simp only [cv, mul_one]
    rw [← Equiv.sum_comp ((Equiv.inv _).trans (Equiv.mulRight g⁻¹))]
    apply Finset.sum_congr rfl
    intro w _
    simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulRight, mul_inv_rev, inv_inv]
    rw [mul_comm]
    congr 2
    group
  have h3 : φ * fY lam 1 = fY lam g⁻¹ := by rw [← h1 1, h2]
  rw [h1 z]
  congr 1
  rw [← h3]
  field_simp [fY_one_ne lam]

/-- the central idempotent `E = f(1) Σ_h h f h⁻¹` -/
def EY : Equiv.Perm (Fin n) → ℂ := fun x => fY lam 1 * ∑ h, fY lam (h⁻¹ * x * h)

lemma EY_conj (g x : Equiv.Perm (Fin n)) : EY lam (g * x * g⁻¹) = EY lam x := by
  simp only [EY]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulLeft g)]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  simp only [Equiv.coe_mulLeft]
  group

lemma EY_idem : cv (EY lam) (EY lam) = EY lam := by
  have hf1 := fY_one_ne lam
  have key : ∀ x h : Equiv.Perm (Fin n),
      ∑ y, fY lam (h⁻¹ * y * h) * ∑ k, fY lam (k⁻¹ * (y⁻¹ * x) * k) =
        (fY lam 1)⁻¹ * fY lam (h⁻¹ * x * h) := by
    intro x h
    rw [← Equiv.sum_comp (MulAut.conj h).toEquiv]
    have step : ∀ w : Equiv.Perm (Fin n),
        fY lam (h⁻¹ * ((MulAut.conj h).toEquiv w) * h) *
            ∑ k, fY lam (k⁻¹ * (((MulAut.conj h).toEquiv w)⁻¹ * x) * k) =
          ∑ m, fY lam w * fY lam (m⁻¹ * (w⁻¹ * (h⁻¹ * x * h * m))) := by
      intro w
      rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft h)]
      apply Finset.sum_congr rfl
      intro m _
      simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply,
        Equiv.coe_mulLeft]
      congr 2
      · group
      · group
    rw [Finset.sum_congr rfl (fun w _ => step w), Finset.sum_comm]
    have step2 : ∀ m : Equiv.Perm (Fin n),
        ∑ w, fY lam w * fY lam (m⁻¹ * (w⁻¹ * (h⁻¹ * x * h * m))) =
          (fY lam 1)⁻¹ * (fY lam (h⁻¹ * x * h * m) * fY lam m⁻¹) := by
      intro m
      rw [show m⁻¹ = (m⁻¹ : Equiv.Perm (Fin n)) from rfl, lemI lam m (h⁻¹ * x * h * m)]
      field_simp
    rw [Finset.sum_congr rfl (fun m _ => step2 m), ← Finset.mul_sum]
    congr 1
    conv_rhs => rw [← fY_idem lam]
    simp only [cv]
    conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft (h⁻¹ * x * h))]
    apply Finset.sum_congr rfl
    intro m _
    simp only [Equiv.coe_mulLeft]
    congr 2
    group
  funext x
  simp only [cv, EY]
  calc ∑ y, (fY lam 1 * ∑ h, fY lam (h⁻¹ * y * h)) *
        (fY lam 1 * ∑ k, fY lam (k⁻¹ * (y⁻¹ * x) * k))
      = fY lam 1 * fY lam 1 * ∑ h, ∑ y, fY lam (h⁻¹ * y * h) *
          ∑ k, fY lam (k⁻¹ * (y⁻¹ * x) * k) := by
        have hy : ∀ y : Equiv.Perm (Fin n), (fY lam 1 * ∑ h, fY lam (h⁻¹ * y * h)) *
            (fY lam 1 * ∑ k, fY lam (k⁻¹ * (y⁻¹ * x) * k)) =
            fY lam 1 * fY lam 1 * ∑ h, fY lam (h⁻¹ * y * h) *
              ∑ k, fY lam (k⁻¹ * (y⁻¹ * x) * k) := by
          intro y
          rw [← Finset.sum_mul]
          ring
        rw [Finset.sum_congr rfl (fun y _ => hy y), ← Finset.mul_sum, Finset.sum_comm]
    _ = fY lam 1 * ∑ h, fY lam (h⁻¹ * x * h) := by
        simp_rw [key]
        rw [← Finset.mul_sum]
        field_simp


lemma Y_eq : youngRightOperator lam = Rm (eY lam) := by
  ext g h
  simp only [youngRightOperator, Matrix.of_apply, Rm, eY, cv, aY, bY]
  have hR : ∀ w : Equiv.Perm (Fin n), (if w ∈ rowPermutations lam then (1:ℂ) else 0) *
      (if w⁻¹ * (h⁻¹ * g) ∈ columnPermutations lam then sg (w⁻¹ * (h⁻¹ * g)) else 0) =
      if w ∈ rowPermutations lam then
        (if w⁻¹ * (h⁻¹ * g) ∈ columnPermutations lam then sg (w⁻¹ * (h⁻¹ * g)) else 0)
      else 0 := by
    intro w; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun w _ => hR w), Finset.sum_ite_mem, Finset.univ_inter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hc : a⁻¹ * (h⁻¹ * g) ∈ columnPermutations lam
  · rw [if_pos hc, Finset.sum_eq_single_of_mem _ hc]
    · rw [if_pos (by group)]; rfl
    · intro b _ hb
      rw [if_neg]
      intro hg; apply hb; rw [hg]; group
  · rw [if_neg hc]
    apply Finset.sum_eq_zero
    intro b hb
    rw [if_neg]
    intro hg; apply hc; rw [hg]; simpa [mul_assoc] using hb

lemma Rf_eq : Rm (fY lam) = (κY lam)⁻¹ • youngRightOperator lam := by
  rw [Y_eq, fY, Rm_smul]

lemma toEuclideanLin_S :
    Matrix.toEuclideanLin (spechtProjection lam) =
      ((spechtSpace lam).starProjection : _ →ₗ[ℂ] _) := by
  apply (EuclideanSpace.basisFun (Equiv.Perm (Fin n)) ℂ).toBasis.ext
  intro h
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  ext g
  simp [Matrix.toLpLin_apply, spechtProjection, QAlgorithms.ket, EuclideanSpace.inner_single_left,
    Matrix.mulVec_single]

lemma S_Rf : spechtProjection lam * Rm (fY lam) = Rm (fY lam) := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul, toEuclideanLin_S]
  ext1 v
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  rw [Submodule.starProjection_eq_self_iff, Rf_eq, map_smul, LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)

lemma Rf_S : Rm (fY lam) * spechtProjection lam = spechtProjection lam := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul, toEuclideanLin_S]
  ext1 v
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  obtain ⟨u, hu⟩ := LinearMap.mem_range.mp ((spechtSpace lam).starProjection_apply_mem v)
  rw [← hu, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul, Y_eq, Rm_mul]
  congr 3
  simp only [fY]
  rw [cv_smul_right, eY_sq', smul_smul, inv_mul_cancel₀ (κY_ne lam), one_smul]

lemma L_Rm_comm (π : Equiv.Perm (Fin n)) (x : Equiv.Perm (Fin n) → ℂ) :
    leftRegular π * Rm x = Rm x * leftRegular π := by
  ext g h
  simp only [leftRegular, Rm, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (π⁻¹ * g), Finset.sum_eq_single (π * h)]
  · rw [if_pos rfl, if_pos (by group)]
    simp only [one_mul, mul_one]
    congr 1
  · intro k _ hk
    rw [if_neg hk, mul_zero]
  · simp
  · intro k _ hk
    rw [if_neg (by intro h'; apply hk; rw [h']; group), zero_mul]
  · simp

lemma char_eq (π : Equiv.Perm (Fin n)) :
    spechtCharacter lam π = ∑ g, fY lam (g⁻¹ * π⁻¹ * g) := by
  have h1 : (leftRegular π * spechtProjection lam).trace =
      (leftRegular π * Rm (fY lam)).trace := by
    calc (leftRegular π * spechtProjection lam).trace
        = (leftRegular π * (Rm (fY lam) * spechtProjection lam)).trace := by rw [Rf_S]
      _ = ((leftRegular π * Rm (fY lam)) * spechtProjection lam).trace := by
          rw [Matrix.mul_assoc]
      _ = ((Rm (fY lam) * leftRegular π) * spechtProjection lam).trace := by
          rw [L_Rm_comm]
      _ = (Rm (fY lam) * (leftRegular π * spechtProjection lam)).trace := by
          rw [Matrix.mul_assoc]
      _ = ((leftRegular π * spechtProjection lam) * Rm (fY lam)).trace :=
          Matrix.trace_mul_comm _ _
      _ = (leftRegular π * (spechtProjection lam * Rm (fY lam))).trace := by
          rw [Matrix.mul_assoc]
      _ = (leftRegular π * Rm (fY lam)).trace := by rw [S_Rf]
  rw [spechtCharacter, h1]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, leftRegular, Rm, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.sum_eq_single (π⁻¹ * g)]
  · rw [if_pos (by group), one_mul]
    congr 1
  · intro k _ hk
    rw [if_neg (by intro h'; apply hk; rw [h']; group), zero_mul]
  · simp

lemma finrank_eq :
    (Module.finrank ℂ (spechtSpace lam) : ℂ) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℂ) * fY lam 1 := by
  set Rl := Matrix.toEuclideanLin (Rm (fY lam)) with hRl
  have hidem : IsIdempotentElem Rl := by
    rw [IsIdempotentElem, hRl, Module.End.mul_eq_comp, ← Matrix.toLpLin_mul, Rm_mul, fY_idem]
  have hrange : LinearMap.range Rl = spechtSpace lam := by
    rw [hRl, Rf_eq, map_smul, LinearMap.range_smul _ _ (inv_ne_zero (κY_ne lam))]
    rfl
  have htr := ((LinearMap.isProj_range_iff_isIdempotentElem Rl).mpr hidem).trace
  rw [hrange] at htr
  rw [← htr, hRl, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq, Rm_trace]

end Young

section Tensor

variable {n : ℕ}

lemma T_mul (d : ℕ) (π σ : Equiv.Perm (Fin n)) :
    tensorPermutation d n π * tensorPermutation d n σ = tensorPermutation d n (π * σ) := by
  ext y x
  simp only [tensorPermutation, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (x ∘ σ.symm)]
  · rw [if_pos rfl, mul_one]
    rfl
  · intro b _ hb
    rw [if_neg hb, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma T_herm (d : ℕ) (π : Equiv.Perm (Fin n)) :
    (tensorPermutation d n π)ᴴ = tensorPermutation d n π⁻¹ := by
  ext y x
  simp only [Matrix.conjTranspose_apply, tensorPermutation, Matrix.of_apply]
  have key : (x = y ∘ π.symm) ↔ (y = x ∘ (π⁻¹).symm) := by
    constructor
    · rintro rfl; funext i; simp [Equiv.Perm.inv_def]
    · rintro rfl; funext i; simp [Equiv.Perm.inv_def]
  by_cases h : x = y ∘ π.symm
  · rw [if_pos h, if_pos (key.mp h), star_one]
  · rw [if_neg h, if_neg (fun h' => h (key.mpr h')), star_zero]

/-- the operator `∑_π c(π) P_π` -/
def Tm (d : ℕ) (c : Equiv.Perm (Fin n) → ℂ) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  ∑ π, c π • tensorPermutation d n π

lemma Tm_cv (d : ℕ) (x y : Equiv.Perm (Fin n) → ℂ) : Tm d (cv x y) = Tm d x * Tm d y := by
  simp only [Tm]
  rw [Finset.sum_mul_sum]
  simp only [smul_mul_smul_comm, T_mul, cv, Finset.sum_smul]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft w)]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]

lemma Tm_dl (d : ℕ) (g : Equiv.Perm (Fin n)) : Tm d (dl g) = tensorPermutation d n g := by
  simp [Tm, dl, ite_smul, Finset.sum_ite_eq']

end Tensor

section Proj

variable {d n : ℕ} (lam : Partition d n)

lemma iso_eq : isotypicProjector lam = Tm d (EY lam) := by
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hfr : ((Module.finrank ℂ (spechtSpace lam) : ℂ) / (n.factorial : ℂ)) = fY lam 1 := by
    rw [finrank_eq]
    simp only [Fintype.card_perm, Fintype.card_fin]
    field_simp
  rw [isotypicProjector, hfr, Tm, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro π _
  rw [smul_smul, char_eq, inv_inv]
  rfl

lemma iso_idem : isotypicProjector lam * isotypicProjector lam = isotypicProjector lam := by
  rw [iso_eq, ← Tm_cv, EY_idem]

lemma iso_comm (g : Equiv.Perm (Fin n)) :
    tensorPermutation d n g * isotypicProjector lam =
      isotypicProjector lam * tensorPermutation d n g := by
  rw [iso_eq, ← Tm_dl d g, ← Tm_cv, ← Tm_cv, cv_dl_left, cv_dl_right]
  refine congrArg (Tm d) (funext fun z => ?_)
  have h1 : z * g⁻¹ = g * (g⁻¹ * z) * g⁻¹ := by group
  rw [h1, EY_conj]

lemma S_herm : (spechtProjection lam)ᴴ = spechtProjection lam := by
  ext g h
  simp only [Matrix.conjTranspose_apply, spechtProjection, Matrix.of_apply]
  have e1 : star (inner ℂ (QAlgorithms.ket h)
      ((spechtSpace lam).starProjection (QAlgorithms.ket g))) =
      inner ℂ ((spechtSpace lam).starProjection (QAlgorithms.ket g)) (QAlgorithms.ket h) :=
    inner_conj_symm _ _
  rw [e1, Submodule.inner_starProjection_left_eq_right]

lemma L_herm (π : Equiv.Perm (Fin n)) : (leftRegular π)ᴴ = leftRegular π⁻¹ := by
  ext g h
  simp only [Matrix.conjTranspose_apply, leftRegular, Matrix.of_apply]
  have key : (h = π * g) ↔ (g = π⁻¹ * h) := by
    constructor
    · rintro rfl; group
    · rintro rfl; group
  by_cases hh : h = π * g
  · rw [if_pos hh, if_pos (key.mp hh), star_one]
  · rw [if_neg hh, if_neg (fun h' => hh (key.mpr h')), star_zero]

lemma char_conj (π : Equiv.Perm (Fin n)) :
    star (spechtCharacter lam π) = spechtCharacter lam π⁻¹ := by
  rw [spechtCharacter, spechtCharacter, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    S_herm, L_herm, Matrix.trace_mul_comm]

lemma iso_herm : (isotypicProjector lam)ᴴ = isotypicProjector lam := by
  rw [isotypicProjector, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_smul, T_herm]
  have hc : star ((Module.finrank ℂ (spechtSpace lam) : ℂ) / (n.factorial : ℂ)) =
      (Module.finrank ℂ (spechtSpace lam) : ℂ) / (n.factorial : ℂ) := by
    rw [star_div₀, star_natCast, star_natCast]
  rw [hc]
  congr 1
  conv_lhs => rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
  apply Finset.sum_congr rfl
  intro π _
  simp only [Equiv.inv_apply, inv_inv, char_conj]

end Proj

section Center

variable {n : ℕ}

lemma cv_zero_left (y : Equiv.Perm (Fin n) → ℂ) : cv 0 y = 0 := by
  funext z; simp [cv]

lemma cv_zero_right (x : Equiv.Perm (Fin n) → ℂ) : cv x 0 = 0 := by
  funext z; simp [cv]

/-- `Σ_{i ≠ j} δ_{(i j)}` in the group algebra -/
def Jg2 : Equiv.Perm (Fin n) → ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else dl (Equiv.swap i j)

lemma Jg2_apply (z : Equiv.Perm (Fin n)) :
    (Jg2 : Equiv.Perm (Fin n) → ℂ) z =
      ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else (if z = Equiv.swap i j then 1 else 0) := by
  unfold Jg2
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j
  · simp [h]
  · simp [h, dl]

lemma Jg2_conj (h x : Equiv.Perm (Fin n)) :
    (Jg2 : Equiv.Perm (Fin n) → ℂ) (h * x * h⁻¹) = Jg2 x := by
  rw [Jg2_apply, Jg2_apply]
  rw [← Equiv.sum_comp h]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp h]
  apply Finset.sum_congr rfl
  intro j _
  have e1 : (h i = h j) ↔ (i = j) := h.injective.eq_iff
  have e2 : (h * x * h⁻¹ = Equiv.swap (h i) (h j)) ↔ (x = Equiv.swap i j) := by
    rw [Equiv.swap_apply_apply, mul_left_inj, mul_right_inj]
  by_cases h1 : i = j
  · rw [if_pos (e1.mpr h1), if_pos h1]
  · rw [if_neg (fun h' => h1 (e1.mp h')), if_neg h1]
    by_cases h2 : x = Equiv.swap i j
    · rw [if_pos (e2.mpr h2), if_pos h2]
    · rw [if_neg (fun h' => h2 (e2.mp h')), if_neg h2]

lemma cv_Jg2_dl (g : Equiv.Perm (Fin n)) : cv Jg2 (dl g) = cv (dl g) Jg2 := by
  rw [cv_dl_right, cv_dl_left]
  funext z
  have : z * g⁻¹ = g * (g⁻¹ * z) * g⁻¹ := by group
  rw [this, Jg2_conj]

lemma cv_Jg2_comm (x : Equiv.Perm (Fin n) → ℂ) : cv Jg2 x = cv x Jg2 := by
  conv_lhs => rw [decomp x]
  conv_rhs => rw [decomp x]
  rw [cv_sum_right, cv_sum_left]
  apply Finset.sum_congr rfl
  intro g _
  rw [cv_smul_right, cv_smul_left, cv_Jg2_dl]

variable {d : ℕ} (lam : Partition d n)

/-- the scalar by which the class sum of transpositions acts on the `λ` block -/
def cE : ℂ := ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else eY lam (Equiv.swap i j)

lemma cv_Jg2_fY_exists : ∃ c : ℂ, cv Jg2 (fY lam) = c • fY lam := by
  have h1 : cv Jg2 (fY lam) = cv (fY lam) (cv Jg2 (fY lam)) := by
    calc cv Jg2 (fY lam) = cv Jg2 (cv (fY lam) (fY lam)) := by rw [fY_idem]
      _ = cv (cv Jg2 (fY lam)) (fY lam) := by rw [cv_assoc]
      _ = cv (cv (fY lam) Jg2) (fY lam) := by rw [cv_Jg2_comm]
      _ = cv (fY lam) (cv Jg2 (fY lam)) := by rw [cv_assoc]
  choose φ hφ using fY_mid lam
  refine ⟨∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else φ (Equiv.swap i j), ?_⟩
  rw [h1]
  unfold Jg2
  rw [cv_sum_left, cv_sum_right, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [cv_sum_left, cv_sum_right, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j
  · rw [if_pos h, if_pos h, cv_zero_left, cv_zero_right, zero_smul]
  · rw [if_neg h, if_neg h, hφ]

lemma cv_Jg2_fY : cv Jg2 (fY lam) = cE lam • fY lam := by
  obtain ⟨c, hc⟩ := cv_Jg2_fY_exists lam
  have h1 : cv Jg2 (fY lam) 1 = c * fY lam 1 := by rw [hc]; rfl
  have h2 : cv Jg2 (fY lam) 1 = (κY lam)⁻¹ * cE lam := by
    unfold Jg2 cE
    rw [cv_sum_left, Finset.sum_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [cv_sum_left, Finset.sum_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j
    · rw [if_pos h, if_pos h, cv_zero_left, mul_zero]; rfl
    · rw [if_neg h, if_neg h, cv_dl_left]
      simp only [mul_one, Equiv.swap_inv, fY, Pi.smul_apply, smul_eq_mul]
  have hc' : c = cE lam := by
    rw [h1, fY_one] at h2
    have h3 : (κY lam)⁻¹ * c = (κY lam)⁻¹ * cE lam := by rw [mul_comm]; exact h2
    exact mul_left_cancel₀ (inv_ne_zero (κY_ne lam)) h3
  rw [hc, hc']

lemma cv_Jg2_EY : cv Jg2 (EY lam) = cE lam • EY lam := by
  funext z
  have key : ∀ h : Equiv.Perm (Fin n),
      ∑ w, Jg2 w * fY lam (h⁻¹ * (w⁻¹ * z) * h) = cE lam * fY lam (h⁻¹ * z * h) := by
    intro h
    have hc := congrFun (cv_Jg2_fY lam) (h⁻¹ * z * h)
    simp only [cv, Pi.smul_apply, smul_eq_mul] at hc
    rw [← hc]
    rw [← Equiv.sum_comp (MulAut.conj h).toEquiv]
    apply Finset.sum_congr rfl
    intro u _
    simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply]
    rw [Jg2_conj]
    congr 2
    group
  simp only [cv, EY, Pi.smul_apply, smul_eq_mul]
  calc ∑ w, Jg2 w * (fY lam 1 * ∑ h, fY lam (h⁻¹ * (w⁻¹ * z) * h))
      = ∑ w, ∑ h, fY lam 1 * (Jg2 w * fY lam (h⁻¹ * (w⁻¹ * z) * h)) := by
        apply Finset.sum_congr rfl
        intro w _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro h _
        ring
    _ = ∑ h, ∑ w, fY lam 1 * (Jg2 w * fY lam (h⁻¹ * (w⁻¹ * z) * h)) := Finset.sum_comm
    _ = ∑ h, fY lam 1 * (cE lam * fY lam (h⁻¹ * z * h)) := by
        apply Finset.sum_congr rfl
        intro h _
        rw [← Finset.mul_sum, key]
    _ = cE lam * (fY lam 1 * ∑ h, fY lam (h⁻¹ * z * h)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro h _
        ring

end Center

section Ops

variable {n : ℕ}

/-- the sum of all transpositions over ordered pairs, `Σ_{i ≠ j} P_{(i j)}` -/
def J2op (n d : ℕ) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else tensorPermutation d n (Equiv.swap i j)

lemma Tm_sum' (d : ℕ) {ι : Type*} (s : Finset ι) (u : ι → Equiv.Perm (Fin n) → ℂ) :
    Tm d (∑ i ∈ s, u i) = ∑ i ∈ s, Tm d (u i) := by
  unfold Tm
  simp only [Finset.sum_apply, Finset.sum_smul]
  rw [Finset.sum_comm]

lemma Tm_smul' (d : ℕ) (c : ℂ) (x : Equiv.Perm (Fin n) → ℂ) : Tm d (c • x) = c • Tm d x := by
  unfold Tm
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro π _
  simp [smul_smul]

lemma Tm_zero' (d : ℕ) : Tm d (0 : Equiv.Perm (Fin n) → ℂ) = 0 := by
  simp [Tm]

lemma Tm_Jg2 (d : ℕ) : Tm d (Jg2 : Equiv.Perm (Fin n) → ℂ) = J2op n d := by
  unfold Jg2 J2op
  rw [Tm_sum']
  apply Finset.sum_congr rfl
  intro i _
  rw [Tm_sum']
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j
  · rw [if_pos h, if_pos h]; exact Tm_zero' d
  · rw [if_neg h, if_neg h]; exact Tm_dl d _

theorem J2op_iso {d : ℕ} (lam : Partition d n) :
    J2op n d * isotypicProjector lam = cE lam • isotypicProjector lam := by
  rw [iso_eq, ← Tm_Jg2, ← Tm_cv, cv_Jg2_EY, Tm_smul']

end Ops

section EYswap

variable {d n : ℕ} (lam : Partition d n)

lemma cell_inj {a b : Fin n} (h1 : rw' lam a = rw' lam b) (h2 : cl lam a = cl lam b) : a = b := by
  have : (cellNumbering lam).symm a = (cellNumbering lam).symm b :=
    Subtype.ext (Prod.ext h1 h2)
  exact (cellNumbering lam).symm.injective this

lemma eY_apply (z : Equiv.Perm (Fin n)) :
    eY lam z = ∑ w, if w ∈ rowPermutations lam ∧ w⁻¹ * z ∈ columnPermutations lam then
      sg (w⁻¹ * z) else 0 := by
  unfold eY cv aY bY
  apply Finset.sum_congr rfl
  intro w _
  by_cases h1 : w ∈ rowPermutations lam <;> by_cases h2 : w⁻¹ * z ∈ columnPermutations lam <;>
    simp [h1, h2]

lemma eY_swap_row {i j : Fin n} (h : rw' lam i = rw' lam j) :
    eY lam (Equiv.swap i j) = 1 := by
  rw [eY_apply, Finset.sum_eq_single (Equiv.swap i j)]
  · rw [if_pos ⟨swap_mem_R lam h, by rw [inv_mul_cancel]; exact one_mem_C lam⟩, inv_mul_cancel]
    simp [sg]
  · intro w _ hw
    rw [if_neg]
    rintro ⟨hR, hC⟩
    apply hw
    have hR' : w⁻¹ * Equiv.swap i j ∈ rowPermutations lam :=
      R_mul lam (R_inv lam hR) (swap_mem_R lam h)
    have := R_inter_C lam hR' hC
    rw [inv_mul_eq_one] at this
    exact this
  · simp

lemma eY_swap_col {i j : Fin n} (hij : i ≠ j) (h : cl lam i = cl lam j) :
    eY lam (Equiv.swap i j) = -1 := by
  rw [eY_apply, Finset.sum_eq_single 1]
  · rw [if_pos ⟨one_mem_R lam, by rw [inv_one, one_mul]; exact swap_mem_C lam h⟩]
    rw [inv_one, one_mul]
    simp [sg, Equiv.Perm.sign_swap hij]
  · intro w _ hw
    rw [if_neg]
    rintro ⟨hR, hC⟩
    apply hw
    have hC' : w⁻¹ ∈ columnPermutations lam := by
      have := C_mul lam hC (swap_mem_C lam h)
      simpa [mul_assoc] using this
    have := R_inter_C lam (R_inv lam hR) hC'
    exact inv_eq_one.mp this
  · simp

lemma eY_swap_other {i j : Fin n} (h1 : rw' lam i ≠ rw' lam j) (h2 : cl lam i ≠ cl lam j) :
    eY lam (Equiv.swap i j) = 0 := by
  rw [eY_apply]
  apply Finset.sum_eq_zero
  intro w _
  rw [if_neg]
  rintro ⟨hR, hC⟩
  set q := w⁻¹ * Equiv.swap i j with hq
  have hwq : w * q = Equiv.swap i j := by rw [hq]; group
  rw [mem_R] at hR
  rw [mem_C] at hC
  have hfix : ∀ x, x ≠ i → x ≠ j → q x = x := by
    intro x hxi hxj
    apply cell_inj lam
    · have e1 := hR (q x)
      have e2 : w (q x) = x := by
        have := congrArg (fun p : Equiv.Perm (Fin n) => p x) hwq
        simp only [Equiv.Perm.mul_apply] at this
        rw [this, Equiv.swap_apply_of_ne_of_ne hxi hxj]
      rw [e2] at e1
      exact e1.symm
    · exact hC x
  have e3 : w (q j) = i := by
    have := congrArg (fun p : Equiv.Perm (Fin n) => p j) hwq
    simp only [Equiv.Perm.mul_apply] at this
    rw [this, Equiv.swap_apply_right]
  have hrow : rw' lam (q j) = rw' lam i := by
    have := hR (q j)
    rw [e3] at this
    exact this.symm
  have hcol : cl lam (q j) = cl lam j := hC j
  by_cases hqi : q j = i
  · apply h2
    rw [← hqi]
    exact hcol
  by_cases hqj : q j = j
  · apply h1
    rw [← hrow, hqj]
  have := hfix (q j) hqi hqj
  exact hqj (q.injective this)

lemma eY_swap {i j : Fin n} (hij : i ≠ j) :
    eY lam (Equiv.swap i j) =
      (if rw' lam i = rw' lam j then 1 else 0) - (if cl lam i = cl lam j then 1 else 0) := by
  by_cases h1 : rw' lam i = rw' lam j
  · have h2 : cl lam i ≠ cl lam j := fun h2 => hij (cell_inj lam h1 h2)
    rw [eY_swap_row lam h1, if_pos h1, if_neg h2]
    ring
  · by_cases h2 : cl lam i = cl lam j
    · rw [eY_swap_col lam hij h2, if_neg h1, if_pos h2]
      ring
    · rw [eY_swap_other lam h1 h2, if_neg h1, if_neg h2]
      ring

lemma cE_eq : cE lam = ∑ i : Fin n,
    (((lam.val.rowLen (rw' lam i) : ℕ) : ℂ) - ((lam.val.colLen (cl lam i) : ℕ) : ℂ)) := by
  unfold cE
  apply Finset.sum_congr rfl
  intro i _
  have e : ∀ j, (if i = j then (0 : ℂ) else eY lam (Equiv.swap i j)) =
      (if rw' lam j = rw' lam i then 1 else 0) - (if cl lam j = cl lam i then 1 else 0) := by
    intro j
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, eY_swap lam h]
      simp only [eq_comm]
  simp_rw [e]
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole, card_row, card_col]

lemma sum_cells (F : ℕ × ℕ → ℂ) :
    ∑ i : Fin n, F ((cellNumbering lam).symm i).val = ∑ c ∈ lam.val.cells, F c := by
  rw [Equiv.sum_comp (cellNumbering lam).symm (fun c => F c.val)]
  exact Finset.sum_coe_sort lam.val.cells F

end EYswap

section Shape

variable {k d : ℕ} (hk : 1 ≤ k) (lam : Partition d (k + 1))
  (hlam : lam.val.rowLens = 2 :: List.replicate (k - 1) 1)

include hk hlam

lemma shape_colLen0 : lam.val.colLen 0 = k := by
  rw [← YoungDiagram.length_rowLens, hlam]
  simp
  omega

lemma shape_rowLen_lt (r : ℕ) (hr : r < k) : lam.val.rowLen r = if r = 0 then 2 else 1 := by
  have hlen : r < lam.val.rowLens.length := by
    rw [YoungDiagram.length_rowLens, shape_colLen0 hk lam hlam]
    exact hr
  have h1 := YoungDiagram.get_rowLens (μ := lam.val) (i := r) (h := hlen)
  rw [← h1, List.getElem_of_eq hlam]
  rcases r with _ | r
  · simp
  · simp

lemma shape_rowLen_ge (r : ℕ) (hr : k ≤ r) : lam.val.rowLen r = 0 := by
  by_contra h
  have h2 : (r, 0) ∈ lam.val := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h)
  have h3 := YoungDiagram.mem_iff_lt_colLen.mp h2
  rw [shape_colLen0 hk lam hlam] at h3
  omega

lemma shape_colLen1 : lam.val.colLen 1 = 1 := by
  have h0 : (0, 1) ∈ lam.val := YoungDiagram.mem_iff_lt_rowLen.mpr (by
    rw [shape_rowLen_lt hk lam hlam 0 (by omega)]; simp)
  have h1 : (1, 1) ∉ lam.val := by
    rw [YoungDiagram.mem_iff_lt_rowLen]
    by_cases hk1 : 1 < k
    · rw [shape_rowLen_lt hk lam hlam 1 hk1]; simp
    · rw [shape_rowLen_ge hk lam hlam 1 (by omega)]; simp
  have a := YoungDiagram.mem_iff_lt_colLen.mp h0
  have b : ¬ 1 < lam.val.colLen 1 := fun h => h1 (YoungDiagram.mem_iff_lt_colLen.mpr h)
  omega

lemma shape_cells : lam.val.cells = insert (0, 1) ((Finset.range k).image fun r => (r, 0)) := by
  ext ⟨r, c⟩
  simp only [YoungDiagram.mem_cells, Finset.mem_insert, Finset.mem_image, Finset.mem_range,
    Prod.mk.injEq]
  rw [YoungDiagram.mem_iff_lt_rowLen]
  constructor
  · intro h
    by_cases hr : r < k
    · rw [shape_rowLen_lt hk lam hlam r hr] at h
      by_cases hr0 : r = 0
      · subst hr0
        rw [if_pos rfl] at h
        rcases (by omega : c = 0 ∨ c = 1) with hc | hc
        · right; exact ⟨0, by omega, rfl, hc.symm⟩
        · left; exact ⟨rfl, hc⟩
      · rw [if_neg hr0] at h
        right
        exact ⟨r, hr, rfl, by omega⟩
    · rw [shape_rowLen_ge hk lam hlam r (by omega)] at h
      omega
  · rintro (⟨rfl, rfl⟩ | ⟨r', hr', rfl, rfl⟩)
    · rw [shape_rowLen_lt hk lam hlam 0 (by omega)]; simp
    · rw [shape_rowLen_lt hk lam hlam r' hr']; split_ifs <;> omega

lemma shape_sum : ∑ c ∈ lam.val.cells,
    (((lam.val.rowLen c.1 : ℕ) : ℂ) - ((lam.val.colLen c.2 : ℕ) : ℂ)) =
      2 + (k : ℂ) - (k : ℂ) ^ 2 := by
  rw [shape_cells hk lam hlam, Finset.sum_insert, Finset.sum_image]
  · simp only
    rw [shape_rowLen_lt hk lam hlam 0 (by omega), shape_colLen1 hk lam hlam,
      shape_colLen0 hk lam hlam]
    have hsum : ∑ x ∈ Finset.range k, (((lam.val.rowLen x : ℕ) : ℂ) - ((k : ℕ) : ℂ)) =
        ∑ x ∈ Finset.range k, ((((if x = 0 then 2 else 1 : ℕ)) : ℂ) - ((k : ℕ) : ℂ)) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [shape_rowLen_lt hk lam hlam x (Finset.mem_range.mp hx)]
    rw [hsum]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_ne_zero, if_false, if_true, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    push_cast
    ring
  · intro a _ b _ h
    exact (Prod.mk.inj h).1
  · simp

theorem J2op_iso_shape :
    J2op (k + 1) d * isotypicProjector lam = (2 + (k : ℂ) - (k : ℂ) ^ 2) • isotypicProjector lam := by
  rw [J2op_iso, cE_eq, ← shape_sum hk lam hlam]
  congr 1
  exact sum_cells lam (fun c => (((lam.val.rowLen c.1 : ℕ) : ℂ) - ((lam.val.colLen c.2 : ℕ) : ℂ)))

end Shape


section Wedge

variable {k d : ℕ}

/-- the sign of a permutation as a complex number -/
def sgc {m : ℕ} (σ : Equiv.Perm (Fin m)) : ℂ := (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ)

lemma sgc_mul_self {m : ℕ} (σ : Equiv.Perm (Fin m)) : sgc σ * sgc σ = 1 := by
  unfold sgc
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

lemma star_sgc {m : ℕ} (σ : Equiv.Perm (Fin m)) : star (sgc σ) = sgc σ := by
  unfold sgc
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

lemma sgc_mul_swap {m : ℕ} (σ : Equiv.Perm (Fin m)) {a b : Fin m} (hab : a ≠ b) :
    sgc (σ * Equiv.swap a b) = - sgc σ := by
  unfold sgc
  rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab]
  simp

/-- `trace (A * |v⟩⟨v|) = Σ_x Σ_y conj(v x) A x y v y` -/
lemma trace_mul_proj {κ : Type} [Fintype κ] (A : Matrix κ κ ℂ) (v : κ → ℂ) :
    (A * proj v).trace = ∑ x, ∑ y, star (v x) * A x y * v y := by
  unfold Matrix.trace
  simp only [Matrix.diag, Matrix.mul_apply, proj, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- expansion of the bilinear form for a vector given as a sum of point masses -/
lemma bilin_expand {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    (A : Matrix κ κ ℂ) (E : ι → κ) (w : ι → ℂ) :
    (∑ x, ∑ y, star (∑ σ, if x = E σ then w σ else 0) * A x y *
        (∑ σ, if y = E σ then w σ else 0)) =
      ∑ τ, ∑ σ, star (w τ) * A (E τ) (E σ) * w σ := by
  have h1 : ∀ x : κ, (∑ y, star (∑ σ, if x = E σ then w σ else 0) * A x y *
        (∑ σ, if y = E σ then w σ else 0)) =
      star (∑ σ, if x = E σ then w σ else 0) * ∑ σ, A x (E σ) * w σ := by
    intro x
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.sum_eq_single (E σ)]
    · simp
      ring
    · intro b _ hb
      simp [hb]
    · simp
  simp_rw [h1]
  have h2 : ∀ x : κ, star (∑ σ, if x = E σ then w σ else 0) =
      ∑ σ, if x = E σ then star (w σ) else 0 := by
    intro x
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro σ _
    split_ifs <;> simp
  simp_rw [h2, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro τ _
  rw [Finset.sum_eq_single (E τ)]
  · rw [if_pos rfl, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    ring
  · intro b _ hb
    simp [hb]
  · simp


/-- a permutation of `Fin k` as a configuration of `k` qudits (needs `k ≤ d`) -/
def emb (hkd : k ≤ d) (σ : Equiv.Perm (Fin k)) : Fin k → Fin d :=
  fun i => ⟨(σ i : ℕ), lt_of_lt_of_le (σ i).isLt hkd⟩

lemma emb_injective (hkd : k ≤ d) : Function.Injective (emb hkd) := by
  intro σ τ h
  ext i
  have := congrFun h i
  simp only [emb, Fin.mk.injEq] at this
  exact this

lemma wedge_eq (hkd : k ≤ d) (y : Fin k → Fin d) :
    wedgeVec k d y = ∑ σ : Equiv.Perm (Fin k),
      if y = emb hkd σ then ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)⁻¹ * sgc σ else 0 := by
  unfold wedgeVec
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have : (∀ i, ((y i : ℕ) = (σ i : ℕ))) ↔ y = emb hkd σ := by
    constructor
    · intro h; funext i; exact Fin.ext (h i)
    · intro h i; rw [h]; rfl
  by_cases hy : y = emb hkd σ
  · rw [if_pos (this.mpr hy), if_pos hy]; rfl
  · rw [if_neg (fun h => hy (this.mp h)), if_neg hy, mul_zero]

/-- the normalization `1/√k!` -/
def cc (k : ℕ) : ℂ := ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)⁻¹

lemma star_cc (k : ℕ) : star (cc k) = cc k := by
  unfold cc
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

lemma cc_mul_cc (k : ℕ) : cc k * cc k = ((k.factorial : ℂ))⁻¹ := by
  unfold cc
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  simp

/-- the configuration `(0, σ(0), …, σ(k-1))` of `k + 1` qudits -/
def Ecfg (hkd : k ≤ d) (hk : 1 ≤ k) (σ : Equiv.Perm (Fin k)) : Fin (k + 1) → Fin d :=
  Fin.cons (⟨0, by omega⟩ : Fin d) (emb hkd σ)

lemma Ecfg_zero (hkd : k ≤ d) (hk : 1 ≤ k) (σ : Equiv.Perm (Fin k)) :
    Ecfg hkd hk σ 0 = ⟨0, by omega⟩ := by
  simp [Ecfg]

lemma Ecfg_succ (hkd : k ≤ d) (hk : 1 ≤ k) (σ : Equiv.Perm (Fin k)) (c : Fin k) :
    Ecfg hkd hk σ c.succ = emb hkd σ c := by
  simp [Ecfg]

lemma Ecfg_injective (hkd : k ≤ d) (hk : 1 ≤ k) : Function.Injective (Ecfg hkd hk) := by
  intro σ τ h
  apply emb_injective hkd
  funext c
  have := congrFun h c.succ
  rwa [Ecfg_succ, Ecfg_succ] at this

lemma v0_eq (hkd : k ≤ d) (hk : 1 ≤ k) :
    (fun x : Fin (k + 1) → Fin d =>
        if (x 0 : ℕ) = 0 then wedgeVec k d (fun i => x i.succ) else 0) =
      fun x => ∑ σ : Equiv.Perm (Fin k), if x = Ecfg hkd hk σ then cc k * sgc σ else 0 := by
  funext x
  by_cases h0 : (x 0 : ℕ) = 0
  · rw [if_pos h0, wedge_eq hkd]
    apply Finset.sum_congr rfl
    intro σ _
    have key : (fun i => x i.succ) = emb hkd σ ↔ x = Ecfg hkd hk σ := by
      constructor
      · intro h
        have hx0 : x 0 = ⟨0, by omega⟩ := Fin.ext h0
        rw [← Fin.cons_self_tail x, hx0]
        unfold Ecfg
        congr 1
      · intro h
        funext c
        rw [h, Ecfg_succ]
    by_cases h : x = Ecfg hkd hk σ
    · rw [if_pos (key.mpr h), if_pos h]; rfl
    · rw [if_neg (fun h' => h (key.mp h')), if_neg h]
  · rw [if_neg h0]
    symm
    apply Finset.sum_eq_zero
    intro σ _
    rw [if_neg]
    intro h
    apply h0
    rw [h, Ecfg_zero]

/-- the bilinear form of `v₀` -/
lemma trace_v0 (hkd : k ≤ d) (hk : 1 ≤ k) (A : Op (k + 1) d) :
    (A * proj (fun x : Fin (k + 1) → Fin d =>
        if (x 0 : ℕ) = 0 then wedgeVec k d (fun i => x i.succ) else 0)).trace =
      ((k.factorial : ℂ))⁻¹ *
        ∑ τ : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k),
          sgc τ * sgc σ * A (Ecfg hkd hk τ) (Ecfg hkd hk σ) := by
  rw [v0_eq hkd hk, trace_mul_proj, bilin_expand, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [star_mul', star_cc, star_sgc, ← cc_mul_cc]
  ring

/-- the vector `v₀ = |0⟩ ⊗ |0 ∧ 1 ∧ ⋯ ∧ (k-1)⟩` of Lemma 7 -/
def v0f (k d : ℕ) : Vec (k + 1) d :=
  fun x => if (x 0 : ℕ) = 0 then wedgeVec k d (fun i => x i.succ) else 0

lemma trace_J2_eq (n d : ℕ) (ρ : Op n d) :
    (J2op n d * ρ).trace = ∑ i : Fin n, ∑ j : Fin n,
      if i = j then 0 else (tensorPermutation d n (Equiv.swap i j) * ρ).trace := by
  unfold J2op
  rw [Finset.sum_mul, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

lemma trace_one_v0 (hkd : k ≤ d) (hk : 1 ≤ k) :
    (proj (v0f k d)).trace = 1 := by
  have h := trace_v0 hkd hk (1 : Op (k + 1) d)
  rw [Matrix.one_mul] at h
  unfold v0f
  rw [h]
  have hT : ∀ τ σ : Equiv.Perm (Fin k), sgc τ * sgc σ *
      (1 : Op (k + 1) d) (Ecfg hkd hk τ) (Ecfg hkd hk σ) = if σ = τ then 1 else 0 := by
    intro τ σ
    rw [Matrix.one_apply]
    by_cases h : σ = τ
    · subst h; rw [if_pos rfl, if_pos rfl, mul_one, sgc_mul_self]
    · rw [if_neg (fun h' => h (Ecfg_injective hkd hk h').symm), if_neg h, mul_zero]
  simp_rw [hT, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp

lemma Ecfg_comp_swap_succ (hkd : k ≤ d) (hk : 1 ≤ k) (a b : Fin k) (σ : Equiv.Perm (Fin k)) :
    Ecfg hkd hk σ ∘ (Equiv.swap a.succ b.succ).symm = Ecfg hkd hk (σ * Equiv.swap a b) := by
  funext i
  refine Fin.cases ?_ (fun c => ?_) i
  · simp only [Function.comp_apply, Equiv.symm_swap]
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a).symm (Fin.succ_ne_zero b).symm,
      Ecfg_zero, Ecfg_zero]
  · simp only [Function.comp_apply, Equiv.symm_swap]
    rw [(Fin.succ_injective k).swap_apply, Ecfg_succ, Ecfg_succ]
    rfl

lemma trace_swap_succ_v0 (hkd : k ≤ d) (hk : 1 ≤ k) {a b : Fin k} (hab : a ≠ b) :
    (tensorPermutation d (k + 1) (Equiv.swap a.succ b.succ) * proj (v0f k d)).trace = -1 := by
  unfold v0f
  rw [trace_v0 hkd hk]
  have hT : ∀ τ σ : Equiv.Perm (Fin k),
      tensorPermutation d (k + 1) (Equiv.swap a.succ b.succ) (Ecfg hkd hk τ) (Ecfg hkd hk σ) =
        if τ = σ * Equiv.swap a b then 1 else 0 := by
    intro τ σ
    simp only [tensorPermutation, Matrix.of_apply, Ecfg_comp_swap_succ]
    by_cases h : τ = σ * Equiv.swap a b
    · rw [if_pos (by rw [h]), if_pos h]
    · rw [if_neg (fun h' => h (Ecfg_injective hkd hk h')), if_neg h]
  simp_rw [hT]
  rw [Finset.sum_comm]
  have h1 : ∀ σ : Equiv.Perm (Fin k),
      (∑ τ, sgc τ * sgc σ * (if τ = σ * Equiv.swap a b then (1 : ℂ) else 0)) = -1 := by
    intro σ
    rw [Finset.sum_eq_single (σ * Equiv.swap a b)]
    · rw [if_pos rfl, sgc_mul_swap σ hab]
      have := sgc_mul_self σ
      linear_combination (-1 : ℂ) * this
    · intro τ _ hτ
      rw [if_neg hτ, mul_zero]
    · simp
  simp_rw [h1]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp

lemma Ecfg_swap_zero_iff (hkd : k ≤ d) (hk : 1 ≤ k) (b : Fin k) (τ σ : Equiv.Perm (Fin k)) :
    Ecfg hkd hk τ = Ecfg hkd hk σ ∘ (Equiv.swap 0 b.succ).symm ↔ τ = σ ∧ (σ b : ℕ) = 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    simp only [Function.comp_apply, Equiv.symm_swap, Equiv.swap_apply_left, Ecfg_zero,
      Ecfg_succ] at h0
    have hσb : (σ b : ℕ) = 0 := by
      have := congrArg Fin.val h0
      simpa [emb] using this.symm
    have hb := congrFun h b.succ
    simp only [Function.comp_apply, Equiv.symm_swap, Equiv.swap_apply_right, Ecfg_zero,
      Ecfg_succ] at hb
    have hτb : (τ b : ℕ) = 0 := by
      have := congrArg Fin.val hb
      simpa [emb] using this
    refine ⟨?_, hσb⟩
    ext c
    by_cases hc : c = b
    · subst hc; rw [hτb, hσb]
    · have hcc := congrFun h c.succ
      simp only [Function.comp_apply, Equiv.symm_swap] at hcc
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero c)
        (fun h' => hc (Fin.succ_injective k h')), Ecfg_succ, Ecfg_succ] at hcc
      have := congrArg Fin.val hcc
      simpa [emb] using this
  · rintro ⟨rfl, h⟩
    funext i
    refine Fin.cases ?_ (fun c => ?_) i
    · simp only [Function.comp_apply, Equiv.symm_swap, Equiv.swap_apply_left, Ecfg_zero,
        Ecfg_succ]
      apply Fin.ext
      simp [emb, h]
    · simp only [Function.comp_apply, Equiv.symm_swap]
      by_cases hc : c = b
      · subst hc
        rw [Equiv.swap_apply_right, Ecfg_zero, Ecfg_succ]
        apply Fin.ext
        simp [emb, h]
      · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero c)
          (fun h' => hc (Fin.succ_injective k h'))]

lemma trace_swap_zero_v0 (hkd : k ≤ d) (hk : 1 ≤ k) (b : Fin k) :
    (tensorPermutation d (k + 1) (Equiv.swap 0 b.succ) * proj (v0f k d)).trace =
      ((k.factorial : ℂ))⁻¹ * ∑ σ : Equiv.Perm (Fin k), if (σ b : ℕ) = 0 then (1 : ℂ) else 0 := by
  unfold v0f
  rw [trace_v0 hkd hk]
  congr 1
  have hT : ∀ τ σ : Equiv.Perm (Fin k),
      tensorPermutation d (k + 1) (Equiv.swap 0 b.succ) (Ecfg hkd hk τ) (Ecfg hkd hk σ) =
        if τ = σ ∧ (σ b : ℕ) = 0 then 1 else 0 := by
    intro τ σ
    simp only [tensorPermutation, Matrix.of_apply]
    by_cases h : τ = σ ∧ (σ b : ℕ) = 0
    · rw [if_pos ((Ecfg_swap_zero_iff hkd hk b τ σ).mpr h), if_pos h]
    · rw [if_neg (fun h' => h ((Ecfg_swap_zero_iff hkd hk b τ σ).mp h')), if_neg h]
  simp_rw [hT]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hσ : (σ b : ℕ) = 0
  · rw [Finset.sum_eq_single σ, if_pos ⟨rfl, hσ⟩, if_pos hσ, mul_one, sgc_mul_self]
    · intro τ _ hτ
      rw [if_neg (fun h => hτ h.1), mul_zero]
    · simp
  · rw [if_neg hσ]
    apply Finset.sum_eq_zero
    intro τ _
    rw [if_neg (fun h => hσ h.2), mul_zero]

lemma sum_fiber_zero (hk : 1 ≤ k) :
    ∑ b : Fin k, ∑ σ : Equiv.Perm (Fin k), (if (σ b : ℕ) = 0 then (1 : ℂ) else 0) =
      (k.factorial : ℂ) := by
  rw [Finset.sum_comm]
  have h1 : ∀ σ : Equiv.Perm (Fin k),
      (∑ b : Fin k, if (σ b : ℕ) = 0 then (1 : ℂ) else 0) = 1 := by
    intro σ
    have hiff : ∀ b : Fin k, (σ b : ℕ) = 0 ↔ b = σ.symm ⟨0, by omega⟩ := by
      intro b
      constructor
      · intro h
        rw [Equiv.eq_symm_apply]
        exact Fin.ext h
      · intro h
        rw [h, Equiv.apply_symm_apply]
    simp_rw [hiff]
    rw [Finset.sum_ite_eq']
    simp
  simp_rw [h1]
  simp [Finset.card_univ, Fintype.card_perm]

lemma trace_J2_v0 (hkd : k ≤ d) (hk : 1 ≤ k) :
    (J2op (k + 1) d * proj (v0f k d)).trace = 2 + (k : ℂ) - (k : ℂ) ^ 2 := by
  rw [trace_J2_eq]
  set g : Fin (k + 1) → Fin (k + 1) → ℂ :=
    fun i j => (tensorPermutation d (k + 1) (Equiv.swap i j) * proj (v0f k d)).trace with hg
  set N : Fin k → ℂ := fun b =>
    ∑ σ : Equiv.Perm (Fin k), if (σ b : ℕ) = 0 then (1 : ℂ) else 0 with hN
  have e0b : ∀ b : Fin k, (if (0 : Fin (k + 1)) = b.succ then (0 : ℂ) else g 0 b.succ) =
      ((k.factorial : ℂ))⁻¹ * N b := by
    intro b
    rw [if_neg (Fin.succ_ne_zero b).symm]
    exact trace_swap_zero_v0 hkd hk b
  have ea0 : ∀ a : Fin k, (if a.succ = (0 : Fin (k + 1)) then (0 : ℂ) else g a.succ 0) =
      ((k.factorial : ℂ))⁻¹ * N a := by
    intro a
    rw [if_neg (Fin.succ_ne_zero a)]
    simp only [hg]
    rw [Equiv.swap_comm]
    exact trace_swap_zero_v0 hkd hk a
  have eab : ∀ a b : Fin k, (if a.succ = b.succ then (0 : ℂ) else g a.succ b.succ) =
      (if a = b then 1 else 0) - 1 := by
    intro a b
    by_cases h : a = b
    · subst h; simp
    · rw [if_neg (fun h' => h (Fin.succ_injective k h')), if_neg h]
      simp only [hg]
      rw [trace_swap_succ_v0 hkd hk h]
      ring
  show (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), if i = j then (0 : ℂ) else g i j) = _
  simp only [Fin.sum_univ_succ]
  simp only [e0b, ea0, eab]
  have hNs : ∑ b, N b = (k.factorial : ℂ) := sum_fiber_zero hk
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hNs]
  simp only [if_true, zero_add, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp
  ring

end Wedge

section Glue

lemma T_one' {n d : ℕ} : tensorPermutation d n 1 = 1 := by
  ext y x
  rfl

lemma permOpG_eq_P {n d : ℕ} (π : Equiv.Perm (Fin n)) :
    permOpG d π = tensorPermutation d n π := rfl

lemma symPair_eq {n d : ℕ} (i j : Fin n) :
    symPair d i j = (1 / 2 : ℂ) • (1 + tensorPermutation d n (Equiv.swap i j)) := rfl

lemma trace_symPair {n d : ℕ} (i j : Fin n) (ρ : Op n d) :
    (symPair d i j * ρ).trace =
      (1 / 2 : ℂ) * (ρ.trace + (tensorPermutation d n (Equiv.swap i j) * ρ).trace) := by
  rw [symPair_eq, Matrix.smul_mul, Matrix.trace_smul, Matrix.add_mul, Matrix.one_mul,
    Matrix.trace_add, smul_eq_mul]

lemma sum_ne_const {n : ℕ} (c : ℂ) :
    (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℂ) else c) = (n : ℂ) * ((n : ℂ) - 1) * c := by
  have h1 : ∀ i : Fin n, (∑ j : Fin n, if i = j then (0 : ℂ) else c) = ((n : ℂ) - 1) * c := by
    intro i
    have h2 : ∀ j : Fin n, (if i = j then (0 : ℂ) else c) = c - (if i = j then c else 0) := by
      intro j
      split_ifs <;> ring
    simp_rw [h2]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  simp_rw [h1]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma pair_sum {n d : ℕ} (ρ : Op n d) :
    (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℂ) else (symPair d i j * ρ).trace) =
      (1 / 2 : ℂ) * ((n : ℂ) * ((n : ℂ) - 1) * ρ.trace + (J2op n d * ρ).trace) := by
  rw [trace_J2_eq, ← sum_ne_const ρ.trace]
  have e : ∀ i j : Fin n, (if i = j then (0 : ℂ) else (symPair d i j * ρ).trace) =
      (1 / 2 : ℂ) * ((if i = j then 0 else ρ.trace) +
        (if i = j then 0 else (tensorPermutation d n (Equiv.swap i j) * ρ).trace)) := by
    intro i j
    by_cases h : i = j
    · simp [h]
    · simp only [if_neg h]
      exact trace_symPair i j ρ
  simp_rw [e, ← Finset.mul_sum, Finset.sum_add_distrib]

lemma sym_pairs {n : ℕ} (F : Fin n → Fin n → ℂ) (hF : ∀ i j, F i j = F j i) :
    2 * ∑ p ∈ (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2), F p.1 p.2 =
      ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else F i j := by
  rw [Finset.sum_filter]
  rw [← Fintype.sum_prod_type' (fun i j => if i = j then (0 : ℂ) else F i j)]
  have e : ∀ p : Fin n × Fin n, (if p.1 = p.2 then (0 : ℂ) else F p.1 p.2) =
      (if p.1 < p.2 then F p.1 p.2 else 0) + (if p.2 < p.1 then F p.1 p.2 else 0) := by
    intro p
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · rw [if_neg (ne_of_lt h), if_pos h, if_neg (not_lt.mpr (le_of_lt h)), add_zero]
    · simp [h]
    · rw [if_neg (ne_of_gt h), if_neg (not_lt.mpr (le_of_lt h)), if_pos h, zero_add]
  simp_rw [e]
  rw [Finset.sum_add_distrib]
  have e2 : (∑ p : Fin n × Fin n, if p.2 < p.1 then F p.1 p.2 else 0) =
      ∑ p : Fin n × Fin n, if p.1 < p.2 then F p.1 p.2 else 0 := by
    rw [← Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n))]
    apply Finset.sum_congr rfl
    intro p _
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    by_cases h : p.1 < p.2
    · simp only [h, ↓reduceIte]
      exact hF _ _
    · simp only [h, ↓reduceIte]
  rw [e2, two_mul]

lemma trace_swap_conj {n d : ℕ} (σ : Op n d)
    (hinv : ∀ π : Equiv.Perm (Fin n),
      tensorPermutation d n π * σ * (tensorPermutation d n π)ᴴ = σ)
    (π : Equiv.Perm (Fin n)) (a b : Fin n) :
    (symPair d (π a) (π b) * σ).trace = (symPair d a b * σ).trace := by
  rw [trace_symPair, trace_symPair]
  congr 2
  rw [Equiv.swap_apply_apply, ← T_mul, ← T_mul]
  have hσ : tensorPermutation d n π⁻¹ * σ * tensorPermutation d n π = σ := by
    have := hinv π⁻¹
    rw [T_herm, inv_inv] at this
    exact this
  have h1 : tensorPermutation d n π * tensorPermutation d n (Equiv.swap a b) *
      tensorPermutation d n π⁻¹ * σ = tensorPermutation d n π *
        (tensorPermutation d n (Equiv.swap a b) * (tensorPermutation d n π⁻¹ * σ)) := by
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm, Matrix.mul_assoc, hσ]

lemma trace_pair_eq {k d : ℕ} (hk : 1 ≤ k) (σ : Op (k + 1) d)
    (hinv : ∀ π : Equiv.Perm (Fin (k + 1)),
      tensorPermutation d (k + 1) π * σ * (tensorPermutation d (k + 1) π)ᴴ = σ)
    {i j : Fin (k + 1)} (hij : i ≠ j) :
    (symPair d i j * σ).trace = (symPair d (0 : Fin (k + 1)) ⟨1, by omega⟩ * σ).trace := by
  have h01 : (0 : Fin (k + 1)) ≠ ⟨1, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have hj'0 : Equiv.swap 0 i j ≠ 0 := by
    intro h
    apply hij
    have : Equiv.swap 0 i j = Equiv.swap 0 i i := by rw [h, Equiv.swap_apply_right]
    exact ((Equiv.swap 0 i).injective this).symm
  have step1 := trace_swap_conj σ hinv (Equiv.swap 0 i) i j
  rw [Equiv.swap_apply_right] at step1
  have step2 := trace_swap_conj σ hinv (Equiv.swap ⟨1, by omega⟩ (Equiv.swap 0 i j)) 0
    (Equiv.swap 0 i j)
  rw [Equiv.swap_apply_of_ne_of_ne h01 hj'0.symm, Equiv.swap_apply_right] at step2
  rw [← step1, ← step2]

lemma twirl_eq {n d : ℕ} (ρ : Op n d) :
    twirl ρ = ((n.factorial : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin n),
      tensorPermutation d n π * ρ * (tensorPermutation d n π)ᴴ := by
  unfold twirl
  rw [Fintype.card_perm, Fintype.card_fin]
  rfl

lemma twirl_inv {n d : ℕ} (ρ : Op n d) (σ : Equiv.Perm (Fin n)) :
    tensorPermutation d n σ * twirl ρ * (tensorPermutation d n σ)ᴴ = twirl ρ := by
  have hs : ∑ π : Equiv.Perm (Fin n), tensorPermutation d n σ *
      (tensorPermutation d n π * ρ * (tensorPermutation d n π)ᴴ) * (tensorPermutation d n σ)ᴴ =
      ∑ π : Equiv.Perm (Fin n), tensorPermutation d n π * ρ * (tensorPermutation d n π)ᴴ := by
    rw [← Equiv.sum_comp (Equiv.mulLeft σ)
      (fun π => tensorPermutation d n π * ρ * (tensorPermutation d n π)ᴴ)]
    apply Finset.sum_congr rfl
    intro π _
    simp only [Equiv.coe_mulLeft]
    rw [← T_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [twirl_eq, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul, hs]

lemma trace_mul_twirl {n d : ℕ} (A ρ : Op n d)
    (hA : ∀ π : Equiv.Perm (Fin n),
      (tensorPermutation d n π)ᴴ * A * tensorPermutation d n π = A) :
    (A * twirl ρ).trace = (A * ρ).trace := by
  rw [twirl_eq, Matrix.mul_smul, Matrix.trace_smul, Finset.mul_sum, Matrix.trace_sum]
  have h1 : ∀ π : Equiv.Perm (Fin n),
      (A * (tensorPermutation d n π * ρ * (tensorPermutation d n π)ᴴ)).trace = (A * ρ).trace := by
    intro π
    rw [show A * (tensorPermutation d n π * ρ * (tensorPermutation d n π)ᴴ) =
        (A * tensorPermutation d n π * ρ) * (tensorPermutation d n π)ᴴ by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm,
      show (tensorPermutation d n π)ᴴ * (A * tensorPermutation d n π * ρ) =
        ((tensorPermutation d n π)ᴴ * A * tensorPermutation d n π) * ρ by
          simp only [Matrix.mul_assoc], hA π]
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul,
    nsmul_eq_mul]
  have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

lemma conj_one_inv {n d : ℕ} (π : Equiv.Perm (Fin n)) :
    (tensorPermutation d n π)ᴴ * tensorPermutation d n π = 1 := by
  rw [T_herm, T_mul, inv_mul_cancel, T_one']

lemma J2op_comm {n d : ℕ} (π : Equiv.Perm (Fin n)) :
    J2op n d * tensorPermutation d n π = tensorPermutation d n π * J2op n d := by
  rw [← Tm_Jg2, ← Tm_dl d π, ← Tm_cv, ← Tm_cv, cv_Jg2_dl]

lemma J2op_conj {n d : ℕ} (π : Equiv.Perm (Fin n)) :
    (tensorPermutation d n π)ᴴ * J2op n d * tensorPermutation d n π = J2op n d := by
  rw [Matrix.mul_assoc, J2op_comm, ← Matrix.mul_assoc, conj_one_inv, Matrix.one_mul]

lemma one_conj {n d : ℕ} (π : Equiv.Perm (Fin n)) :
    (tensorPermutation d n π)ᴴ * (1 : Op n d) * tensorPermutation d n π = 1 := by
  rw [Matrix.mul_one, conj_one_inv]

/-- the value of the ordered pair sum for a state with the right `J2` expectation -/
lemma pair_sum_val {k d : ℕ} (ρ : Op (k + 1) d) (htr : ρ.trace = 1)
    (hJ : (J2op (k + 1) d * ρ).trace = 2 + (k : ℂ) - (k : ℂ) ^ 2) :
    (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
      if i = j then (0 : ℂ) else (symPair d i j * ρ).trace) = (k : ℂ) + 1 := by
  rw [pair_sum, htr, hJ]
  push_cast
  ring

lemma pair_sum_inv {k d : ℕ} (hk : 1 ≤ k) (ρ : Op (k + 1) d)
    (hinv : ∀ π : Equiv.Perm (Fin (k + 1)),
      tensorPermutation d (k + 1) π * ρ * (tensorPermutation d (k + 1) π)ᴴ = ρ) :
    (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
      if i = j then (0 : ℂ) else (symPair d i j * ρ).trace) =
      ((k : ℂ) + 1) * (k : ℂ) * (symPair d (0 : Fin (k + 1)) ⟨1, by omega⟩ * ρ).trace := by
  have e : ∀ i j : Fin (k + 1), (if i = j then (0 : ℂ) else (symPair d i j * ρ).trace) =
      if i = j then (0 : ℂ) else (symPair d (0 : Fin (k + 1)) ⟨1, by omega⟩ * ρ).trace := by
    intro i j
    by_cases h : i = j
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, trace_pair_eq hk ρ hinv h]
  simp_rw [e]
  rw [sum_ne_const]
  push_cast
  ring

lemma solve_one_over_k {k : ℕ} (hk : 1 ≤ k) (t : ℂ)
    (h : (k : ℂ) + 1 = ((k : ℂ) + 1) * (k : ℂ) * t) : t.re = 1 / (k : ℝ) := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hk1 : (k : ℂ) + 1 ≠ 0 := by
    have : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show k + 1 ≠ 0 by omega)
    exact_mod_cast this
  have ht : t = 1 / (k : ℂ) := by
    field_simp
    have := h
    have h2 : ((k : ℂ) + 1) * ((k : ℂ) * t) = ((k : ℂ) + 1) * 1 := by
      rw [mul_one, ← mul_assoc]; exact this.symm
    have := mul_left_cancel₀ hk1 h2
    linear_combination this
  rw [ht]
  have : (1 / (k : ℂ)) = ((1 / (k : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.ofReal_re]

end Glue

section Shape9

variable {k d : ℕ} (hk : 1 ≤ k) (lam : Partition d (k + 1))
  (hlam : lam.val.rowLens = 2 :: List.replicate (k - 1) 1)

include hk hlam

lemma mem00 : ((0, 0) : ℕ × ℕ) ∈ lam.val.cells := by
  rw [shape_cells hk lam hlam]
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩

lemma mem01 : ((0, 1) : ℕ × ℕ) ∈ lam.val.cells := by
  rw [shape_cells hk lam hlam]
  exact Finset.mem_insert_self _ _

/-- position of the cell `(0,0)` -/
def px0 : Fin (k + 1) := cellNumbering lam ⟨(0, 0), mem00 hk lam hlam⟩

/-- position of the cell `(0,1)` -/
def py : Fin (k + 1) := cellNumbering lam ⟨(0, 1), mem01 hk lam hlam⟩

lemma cell_cases (i : Fin (k + 1)) :
    ((cellNumbering lam).symm i).val = (0, 1) ∨
      ∃ r, r < k ∧ ((cellNumbering lam).symm i).val = (r, 0) := by
  have h : ((cellNumbering lam).symm i).val ∈
      insert ((0 : ℕ), (1 : ℕ)) ((Finset.range k).image fun r => (r, 0)) := by
    rw [← shape_cells hk lam hlam]
    exact ((cellNumbering lam).symm i).property
  rcases Finset.mem_insert.mp h with h1 | h1
  · left; exact h1
  · right
    obtain ⟨r, hr, hr2⟩ := Finset.mem_image.mp h1
    exact ⟨r, Finset.mem_range.mp hr, hr2.symm⟩

lemma py_cell : ((cellNumbering lam).symm (py hk lam hlam)).val = (0, 1) := by
  simp [py]

lemma px0_cell : ((cellNumbering lam).symm (px0 hk lam hlam)).val = (0, 0) := by
  simp [px0]

lemma eq_py_of_cell {i : Fin (k + 1)} (h : ((cellNumbering lam).symm i).val = (0, 1)) :
    i = py hk lam hlam := by
  have : (cellNumbering lam).symm i = ⟨(0, 1), mem01 hk lam hlam⟩ := Subtype.ext h
  calc i = cellNumbering lam ((cellNumbering lam).symm i) := (Equiv.apply_symm_apply _ _).symm
    _ = py hk lam hlam := by rw [this]; rfl

lemma eq_px0_of_cell {i : Fin (k + 1)} (h : ((cellNumbering lam).symm i).val = (0, 0)) :
    i = px0 hk lam hlam := by
  have : (cellNumbering lam).symm i = ⟨(0, 0), mem00 hk lam hlam⟩ := Subtype.ext h
  calc i = cellNumbering lam ((cellNumbering lam).symm i) := (Equiv.apply_symm_apply _ _).symm
    _ = px0 hk lam hlam := by rw [this]; rfl

lemma cl_py : cl lam (py hk lam hlam) = 1 := by
  simp only [cl, py_cell hk lam hlam]

lemma rw_py : rw' lam (py hk lam hlam) = 0 := by
  simp only [rw', py_cell hk lam hlam]

lemma cl_px0 : cl lam (px0 hk lam hlam) = 0 := by
  simp only [cl, px0_cell hk lam hlam]

lemma rw_px0 : rw' lam (px0 hk lam hlam) = 0 := by
  simp only [rw', px0_cell hk lam hlam]

lemma px0_ne_py : px0 hk lam hlam ≠ py hk lam hlam := by
  intro h
  have := cl_px0 hk lam hlam
  rw [h, cl_py hk lam hlam] at this
  exact absurd this (by norm_num)

lemma cl_zero_of_ne {i : Fin (k + 1)} (h : i ≠ py hk lam hlam) : cl lam i = 0 := by
  rcases cell_cases hk lam hlam i with h1 | ⟨r, _, h1⟩
  · exact absurd (eq_py_of_cell hk lam hlam h1) h
  · simp only [cl, h1]

lemma eq_of_rw_zero {i : Fin (k + 1)} (h : rw' lam i = 0) :
    i = px0 hk lam hlam ∨ i = py hk lam hlam := by
  rcases cell_cases hk lam hlam i with h1 | ⟨r, _, h1⟩
  · right; exact eq_py_of_cell hk lam hlam h1
  · left
    apply eq_px0_of_cell hk lam hlam
    simp only [rw', h1] at h
    rw [h1, h]

lemma mem_C_iff (π : Equiv.Perm (Fin (k + 1))) :
    π ∈ columnPermutations lam ↔ π (py hk lam hlam) = py hk lam hlam := by
  rw [mem_C]
  constructor
  · intro h
    have h1 := h (py hk lam hlam)
    rw [cl_py hk lam hlam] at h1
    by_contra hne
    rw [cl_zero_of_ne hk lam hlam hne] at h1
    exact absurd h1 (by norm_num)
  · intro h i
    by_cases hi : i = py hk lam hlam
    · rw [hi, h]
    · have hne : π i ≠ py hk lam hlam := by
        intro h'
        apply hi
        apply π.injective
        rw [h', h]
      rw [cl_zero_of_ne hk lam hlam hne, cl_zero_of_ne hk lam hlam hi]

lemma mem_R_iff (π : Equiv.Perm (Fin (k + 1))) :
    π ∈ rowPermutations lam ↔ π = 1 ∨ π = Equiv.swap (px0 hk lam hlam) (py hk lam hlam) := by
  set a := px0 hk lam hlam with ha
  set b := py hk lam hlam with hb
  have hab : a ≠ b := px0_ne_py hk lam hlam
  constructor
  · intro hπ
    rw [mem_R] at hπ
    have hfix : ∀ i, i ≠ a → i ≠ b → π i = i := by
      intro i hia hib
      have hr := hπ i
      have hnz : rw' lam i ≠ 0 := by
        intro h0
        rcases eq_of_rw_zero hk lam hlam h0 with h' | h'
        · exact hia h'
        · exact hib h'
      have hπa : π i ≠ a := by
        intro h'
        apply hnz
        rw [← hr, h', ha, rw_px0 hk lam hlam]
      have hπb : π i ≠ b := by
        intro h'
        apply hnz
        rw [← hr, h', hb, rw_py hk lam hlam]
      apply cell_inj lam hr
      rw [cl_zero_of_ne hk lam hlam hπb, cl_zero_of_ne hk lam hlam hib]
    have hra : rw' lam (π a) = 0 := by rw [hπ a, ha, rw_px0 hk lam hlam]
    have hrb : rw' lam (π b) = 0 := by rw [hπ b, hb, rw_py hk lam hlam]
    rcases eq_of_rw_zero hk lam hlam hra with h1 | h1
    · left
      have h2 : π b = b := by
        rcases eq_of_rw_zero hk lam hlam hrb with h3 | h3
        · exact absurd (π.injective (h3.trans h1.symm)) (Ne.symm hab)
        · exact h3
      ext i
      by_cases hia : i = a
      · rw [hia, h1]; rfl
      · by_cases hib : i = b
        · rw [hib, h2]; rfl
        · rw [hfix i hia hib]; rfl
    · right
      have h2 : π b = a := by
        rcases eq_of_rw_zero hk lam hlam hrb with h3 | h3
        · exact h3
        · exact absurd (π.injective (h3.trans h1.symm)) (Ne.symm hab)
      ext i
      by_cases hia : i = a
      · rw [hia, h1, Equiv.swap_apply_left]
      · by_cases hib : i = b
        · rw [hib, h2, Equiv.swap_apply_right]
        · rw [hfix i hia hib, Equiv.swap_apply_of_ne_of_ne hia hib]
  · rintro (h | h)
    · rw [h]; exact one_mem_R lam
    · rw [h]
      apply swap_mem_R lam
      rw [ha, hb, rw_px0 hk lam hlam, rw_py hk lam hlam]

end Shape9

section ConjAlg

variable {n : ℕ}

/-- conjugation `x ↦ g x g⁻¹` in the group algebra -/
def cj (g : Equiv.Perm (Fin n)) (x : Equiv.Perm (Fin n) → ℂ) : Equiv.Perm (Fin n) → ℂ :=
  fun z => x (g⁻¹ * z * g)

lemma cj_cv (g : Equiv.Perm (Fin n)) (x y : Equiv.Perm (Fin n) → ℂ) :
    cj g (cv x y) = cv (cj g x) (cj g y) := by
  funext z
  simp only [cj, cv]
  rw [← Equiv.sum_comp (MulAut.conj g⁻¹).toEquiv]
  apply Finset.sum_congr rfl
  intro u _
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply, inv_inv]
  congr 2
  group

lemma cj_smul (g : Equiv.Perm (Fin n)) (c : ℂ) (x : Equiv.Perm (Fin n) → ℂ) :
    cj g (c • x) = c • cj g x := by
  funext z; simp [cj]

lemma cv_dl_EY {d : ℕ} (lam : Partition d n) (g : Equiv.Perm (Fin n)) :
    cv (dl g) (EY lam) = cv (EY lam) (dl g) := by
  rw [cv_dl_right, cv_dl_left]
  funext z
  have h1 : z * g⁻¹ = g * (g⁻¹ * z) * g⁻¹ := by group
  rw [h1, EY_conj]

lemma EY_comm {d : ℕ} (lam : Partition d n) (x : Equiv.Perm (Fin n) → ℂ) :
    cv (EY lam) x = cv x (EY lam) := by
  conv_lhs => rw [decomp x]
  conv_rhs => rw [decomp x]
  rw [cv_sum_right, cv_sum_left]
  apply Finset.sum_congr rfl
  intro g _
  rw [cv_smul_right, cv_smul_left, cv_dl_EY]

lemma cj_EY {d : ℕ} (lam : Partition d n) (g : Equiv.Perm (Fin n)) :
    cj g (EY lam) = EY lam := by
  funext z
  simp only [cj]
  have : g⁻¹ * z * g = g⁻¹ * z * g⁻¹⁻¹ := by rw [inv_inv]
  rw [this, EY_conj]

lemma fY_ne_zero {d : ℕ} (lam : Partition d n) : fY lam ≠ 0 := by
  intro h
  have := fY_one_ne lam
  rw [h] at this
  exact this rfl

/-- the central idempotent fixes the primitive idempotent -/
lemma EY_fY {d : ℕ} (lam : Partition d n) : cv (EY lam) (fY lam) = fY lam := by
  set X := cv (EY lam) (fY lam) with hX
  have hXl : cv (fY lam) X = X := by
    rw [hX, ← cv_assoc, ← EY_comm, cv_assoc, fY_idem]
  have hXr : cv X (fY lam) = X := by
    rw [hX, cv_assoc, fY_idem]
  choose φ hφ using fY_mid lam
  have hXt : X = (∑ g, X g * φ g) • fY lam := by
    calc X = cv (fY lam) (cv X (fY lam)) := by rw [hXr, hXl]
      _ = cv (fY lam) (cv (∑ g, X g • dl g) (fY lam)) := by rw [← decomp X]
      _ = (∑ g, X g * φ g) • fY lam := by
        rw [cv_sum_left, cv_sum_right, Finset.sum_smul]
        apply Finset.sum_congr rfl
        intro g _
        rw [cv_smul_left, cv_smul_right, hφ, smul_smul]
  set t := ∑ g, X g * φ g with ht
  have hXX : cv X X = X := by
    rw [hX, cv_assoc, ← cv_assoc (fY lam), ← EY_comm, cv_assoc, fY_idem, ← cv_assoc, EY_idem]
  have ht2 : t * t = t := by
    rw [hXt, cv_smul_left, cv_smul_right, fY_idem, smul_smul] at hXX
    have h1 := congrFun hXX 1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    have h2 := fY_one_ne lam
    exact mul_right_cancel₀ h2 h1
  rcases (by
      have : t * (t - 1) = 0 := by rw [mul_sub, ht2, mul_one, sub_self]
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h) : t = 0 ∨ t = 1) with h0 | h1
  · exfalso
    have hX0 : X = 0 := by rw [hXt, h0, zero_smul]
    have hE0 : cv (EY lam) (EY lam) = 0 := by
      have hEsum : EY lam = fY lam 1 • ∑ h : Equiv.Perm (Fin n), cj h (fY lam) := by
        funext z
        simp only [EY, cj, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      have hE2 : cv (EY lam) (EY lam) =
          cv (EY lam) (fY lam 1 • ∑ h : Equiv.Perm (Fin n), cj h (fY lam)) := by
        rw [← hEsum]
      rw [hE2, cv_smul_right, cv_sum_right]
      have : ∀ h : Equiv.Perm (Fin n), cv (EY lam) (cj h (fY lam)) = 0 := by
        intro h
        rw [← cj_EY lam h, ← cj_cv, ← hX, hX0]
        funext z; rfl
      simp_rw [this]
      simp
    rw [EY_idem] at hE0
    have h1 := congrFun hE0 1
    simp only [EY, Pi.zero_apply] at h1
    have h2 : ∑ h : Equiv.Perm (Fin n), fY lam (h⁻¹ * 1 * h) = (Fintype.card (Equiv.Perm (Fin n)) : ℂ) * fY lam 1 := by
      simp
    rw [h2] at h1
    have h3 := fY_one_ne lam
    have h4 : (Fintype.card (Equiv.Perm (Fin n)) : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    exact h3 (by
      have := mul_eq_zero.mp h1
      rcases this with h | h
      · exact h
      · rcases mul_eq_zero.mp h with h' | h'
        · exact absurd h' h4
        · exact h')
  · rw [hXt, h1, one_smul]

end ConjAlg

section Gen9

variable {k : ℕ}

/-- the qudit `1` -/
def o1 (hk : 1 ≤ k) : Fin (k + 1) := ⟨1, by omega⟩

lemma zero_ne_o1 (hk : 1 ≤ k) : (0 : Fin (k + 1)) ≠ o1 hk := by
  intro h
  have := congrArg Fin.val h
  simp [o1] at this

/-- the transposition `(0 1)` -/
def τ01 (hk : 1 ≤ k) : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 (o1 hk)

/-- the signed indicator of the permutations fixing qudit `0` -/
def bS (k : ℕ) : Equiv.Perm (Fin (k + 1)) → ℂ := fun z => if z 0 = 0 then sg z else 0

lemma one_ne_τ01 (hk : 1 ≤ k) : (1 : Equiv.Perm (Fin (k + 1))) ≠ τ01 hk := by
  intro h
  have := congrArg (fun p : Equiv.Perm (Fin (k + 1)) => p 0) h
  simp only [τ01, Equiv.Perm.one_apply, Equiv.swap_apply_left] at this
  exact zero_ne_o1 hk this

/-- the antisymmetric set `S = {1, …, k}` -/
def S9 (k : ℕ) : Finset (Fin (k + 1)) := Finset.univ.filter fun i => 1 ≤ i.val

lemma S9_card : (S9 k).card = k := by
  have : S9 k = Finset.univ.erase 0 := by
    ext i
    simp only [S9, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      and_true]
    constructor
    · intro h h0; rw [h0] at h; simp at h
    · intro h; exact Nat.one_le_iff_ne_zero.mpr (fun h' => h (Fin.ext h'))
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  simp

lemma Tm_add' {n : ℕ} (d : ℕ) (x y : Equiv.Perm (Fin n) → ℂ) : Tm d (x + y) = Tm d x + Tm d y := by
  unfold Tm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro π _
  simp [add_smul]

lemma Tm_bS {d : ℕ} : Tm d (bS k) = ((k.factorial : ℂ)) • antisymOn d (S9 k) := by
  unfold antisymOn
  rw [S9_card, smul_smul, mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero k), one_smul]
  unfold Tm bS
  have hf : (Finset.univ.filter fun π : Equiv.Perm (Fin (k + 1)) => ∀ i, i ∉ S9 k → π i = i) =
      Finset.univ.filter fun π : Equiv.Perm (Fin (k + 1)) => π 0 = 0 := by
    apply Finset.filter_congr
    intro π _
    constructor
    · intro h; apply h; simp [S9]
    · intro h i hi
      have : i = 0 := by
        simp only [S9, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
        exact Fin.ext (by rw [Fin.val_zero]; omega)
      rw [this, h]
  have hiff : ∀ π : Equiv.Perm (Fin (k + 1)), (∀ i, i ∉ S9 k → π i = i) ↔ π 0 = 0 := by
    intro π
    have := Finset.ext_iff.mp hf π
    simpa using this
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro π _
  by_cases h : π 0 = 0
  · rw [if_pos h, if_pos ((hiff π).mpr h)]; rfl
  · rw [if_neg h, if_neg (fun h' => h ((hiff π).mp h')), zero_smul]

end Gen9

section E2

variable {k d : ℕ} (hk : 1 ≤ k) (lam : Partition d (k + 1))
  (hlam : lam.val.rowLens = 2 :: List.replicate (k - 1) 1)

include hlam in
lemma exists_g : ∃ g : Equiv.Perm (Fin (k + 1)),
    g (px0 hk lam hlam) = o1 hk ∧ g (py hk lam hlam) = 0 := by
  set a := px0 hk lam hlam
  set b := py hk lam hlam
  have hab : a ≠ b := px0_ne_py hk lam hlam
  have ha' : Equiv.swap b 0 a ≠ 0 := by
    intro h
    apply hab
    have : Equiv.swap b 0 a = Equiv.swap b 0 b := by rw [h, Equiv.swap_apply_left]
    exact (Equiv.swap b 0).injective this
  refine ⟨Equiv.swap (Equiv.swap b 0 a) (o1 hk) * Equiv.swap b 0, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne ha'.symm (zero_ne_o1 hk)

/-- a permutation carrying the cells `(0,0), (0,1)` to the qudits `1, 0` -/
def gg : Equiv.Perm (Fin (k + 1)) := Classical.choose (exists_g hk lam hlam)

lemma gg_px0 : gg hk lam hlam (px0 hk lam hlam) = o1 hk :=
  (Classical.choose_spec (exists_g hk lam hlam)).1

lemma gg_py : gg hk lam hlam (py hk lam hlam) = 0 :=
  (Classical.choose_spec (exists_g hk lam hlam)).2

/-- the conjugated Young symmetrizer, with row `{1, 0}` and column `{1, …, k}` -/
def e2 : Equiv.Perm (Fin (k + 1)) → ℂ := cj (gg hk lam hlam) (eY lam)

lemma cj_aY : cj (gg hk lam hlam) (aY lam) = dl 1 + dl (τ01 hk) := by
  funext z
  simp only [cj, aY, Pi.add_apply, dl]
  set g := gg hk lam hlam
  have key : g⁻¹ * z * g ∈ rowPermutations lam ↔ z = 1 ∨ z = τ01 hk := by
    rw [mem_R_iff hk lam hlam]
    have e1 : g⁻¹ * z * g = 1 ↔ z = 1 := by
      constructor
      · intro h
        have : z = g * (g⁻¹ * z * g) * g⁻¹ := by group
        rw [this, h]; group
      · intro h; rw [h]; group
    have e2' : g⁻¹ * z * g = Equiv.swap (px0 hk lam hlam) (py hk lam hlam) ↔ z = τ01 hk := by
      have hs : τ01 hk = g * Equiv.swap (px0 hk lam hlam) (py hk lam hlam) * g⁻¹ := by
        rw [← Equiv.swap_apply_apply, gg_px0, gg_py, τ01, Equiv.swap_comm]
      rw [hs]
      constructor
      · intro h
        have : z = g * (g⁻¹ * z * g) * g⁻¹ := by group
        rw [this, h]
      · intro h; rw [h]; group
    rw [e1, e2']
  by_cases h1 : z = 1
  · have h2 : z ≠ τ01 hk := by rw [h1]; exact one_ne_τ01 hk
    rw [if_pos (key.mpr (Or.inl h1)), if_pos h1, if_neg h2, add_zero]
  · by_cases h2 : z = τ01 hk
    · rw [if_pos (key.mpr (Or.inr h2)), if_neg h1, if_pos h2, zero_add]
    · rw [if_neg (fun h => by rcases key.mp h with h' | h'; exact h1 h'; exact h2 h'),
        if_neg h1, if_neg h2, add_zero]

lemma cj_bY : cj (gg hk lam hlam) (bY lam) = bS k := by
  funext z
  simp only [cj, bY, bS]
  have hgb : gg hk lam hlam (py hk lam hlam) = 0 := gg_py hk lam hlam
  have key : (gg hk lam hlam)⁻¹ * z * gg hk lam hlam ∈ columnPermutations lam ↔ z 0 = 0 := by
    rw [mem_C_iff hk lam hlam, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hgb,
      Equiv.Perm.inv_eq_iff_eq, hgb]
  have hsg : sg ((gg hk lam hlam)⁻¹ * z * gg hk lam hlam) = sg z := by
    have h2 : sg (gg hk lam hlam) * sg (gg hk lam hlam) = 1 := sgc_mul_self _
    rw [sg_mul, sg_mul, sg_inv]
    linear_combination (sg z) * h2
  by_cases h : z 0 = 0
  · rw [if_pos (key.mpr h), if_pos h, hsg]
  · rw [if_neg (fun h' => h (key.mp h')), if_neg h]

lemma e2_eq : e2 hk lam hlam = cv (dl 1 + dl (τ01 hk)) (bS k) := by
  unfold e2 eY
  rw [cj_cv, cj_aY, cj_bY]

end E2

section WV

variable {n : ℕ}

lemma cv_add_left (x y z : Equiv.Perm (Fin n) → ℂ) : cv (x + y) z = cv x z + cv y z := by
  funext t; simp [cv, add_mul, Finset.sum_add_distrib]

lemma cv_add_right (x y z : Equiv.Perm (Fin n) → ℂ) : cv x (y + z) = cv x y + cv x z := by
  funext t; simp [cv, mul_add, Finset.sum_add_distrib]

lemma cv_sub_left (x y z : Equiv.Perm (Fin n) → ℂ) : cv (x - y) z = cv x z - cv y z := by
  funext t; simp [cv, sub_mul, Finset.sum_sub_distrib]

lemma cv_sub_right (x y z : Equiv.Perm (Fin n) → ℂ) : cv x (y - z) = cv x y - cv x z := by
  funext t; simp [cv, mul_sub, Finset.sum_sub_distrib]

lemma idem_zero (x : Equiv.Perm (Fin n) → ℂ) (hx : cv x x = x) (h1 : x 1 = 0) : x = 0 := by
  set Rl := Matrix.toEuclideanLin (Rm x) with hRl
  have hidem : IsIdempotentElem Rl := by
    rw [IsIdempotentElem, hRl, Module.End.mul_eq_comp, ← Matrix.toLpLin_mul, Rm_mul, hx]
  have htr := ((LinearMap.isProj_range_iff_isIdempotentElem Rl).mpr hidem).trace
  have htr0 : LinearMap.trace ℂ _ Rl = 0 := by
    rw [hRl, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq, Rm_trace, h1,
      mul_zero]
  have hfr : (Module.finrank ℂ (LinearMap.range Rl) : ℂ) = 0 := by
    first
      | (rw [← htr]; exact htr0)
      | (rw [htr] at htr0; exact htr0)
  have hfr' : Module.finrank ℂ (LinearMap.range Rl) = 0 := by exact_mod_cast hfr
  have hbot : LinearMap.range Rl = ⊥ := Submodule.finrank_eq_zero.mp hfr'
  have hRl0 : Rl = 0 := LinearMap.range_eq_bot.mp hbot
  have hR : Rm x = 0 := by
    apply Matrix.toEuclideanLin.injective
    rw [← hRl, hRl0, map_zero]
  funext z
  have := congrFun (congrFun hR z) 1
  simpa [Rm] using this

end WV

section WV9

variable {k : ℕ}

/-- `dl 1 + dl (0 1)` -/
def uA (hk : 1 ≤ k) : Equiv.Perm (Fin (k + 1)) → ℂ := dl 1 + dl (τ01 hk)

/-- the SWAP-test projector `(1 + (0 1))/2` in the group algebra -/
def sA (hk : 1 ≤ k) : Equiv.Perm (Fin (k + 1)) → ℂ := (1 / 2 : ℂ) • uA hk

/-- the antisymmetrizer of `{1, …, k}` in the group algebra -/
def aS (k : ℕ) : Equiv.Perm (Fin (k + 1)) → ℂ := ((k.factorial : ℂ))⁻¹ • bS k

lemma τ01_sq (hk : 1 ≤ k) : τ01 hk * τ01 hk = 1 := Equiv.swap_mul_self _ _

lemma uA_sq (hk : 1 ≤ k) : cv (uA hk) (uA hk) = (2 : ℂ) • uA hk := by
  unfold uA
  rw [cv_add_left, cv_add_right, cv_add_right]
  simp only [cv_dl_dl, τ01_sq, one_mul, mul_one]
  rw [two_smul]
  abel

lemma sA_uA (hk : 1 ≤ k) : cv (sA hk) (uA hk) = uA hk := by
  unfold sA
  rw [cv_smul_left, uA_sq, smul_smul]
  norm_num

lemma sA_idem (hk : 1 ≤ k) : cv (sA hk) (sA hk) = sA hk := by
  unfold sA
  rw [cv_smul_left, cv_smul_right, uA_sq, smul_smul, smul_smul]
  norm_num

lemma Tm_sA (d : ℕ) (hk : 1 ≤ k) : Tm d (sA hk) = symPair d (0 : Fin (k + 1)) (o1 hk) := by
  unfold sA uA
  rw [Tm_smul', Tm_add', Tm_dl, Tm_dl, T_one', symPair_eq]
  rfl

lemma Tm_aS (d : ℕ) : Tm d (aS k) = antisymOn d (S9 k) := by
  unfold aS
  rw [Tm_smul', Tm_bS, smul_smul, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero k),
    one_smul]

end WV9

section F2

variable {k d : ℕ} (hk : 1 ≤ k) (lam : Partition d (k + 1))
  (hlam : lam.val.rowLens = 2 :: List.replicate (k - 1) 1)

/-- the conjugated primitive idempotent -/
def f2 : Equiv.Perm (Fin (k + 1)) → ℂ := cj (gg hk lam hlam) (fY lam)

lemma f2_eq : f2 hk lam hlam = (κY lam)⁻¹ • e2 hk lam hlam := by
  unfold f2 e2 fY
  rw [cj_smul]

lemma e2_f2 : e2 hk lam hlam = κY lam • f2 hk lam hlam := by
  rw [f2_eq, smul_smul, mul_inv_cancel₀ (κY_ne lam), one_smul]

lemma f2_idem : cv (f2 hk lam hlam) (f2 hk lam hlam) = f2 hk lam hlam := by
  unfold f2
  rw [← cj_cv, fY_idem]

lemma EY_f2 : cv (EY lam) (f2 hk lam hlam) = f2 hk lam hlam := by
  unfold f2
  conv_lhs => rw [← cj_EY lam (gg hk lam hlam)]
  rw [← cj_cv, EY_fY]

lemma sA_e2 : cv (sA hk) (e2 hk lam hlam) = e2 hk lam hlam := by
  rw [e2_eq, ← cv_assoc]
  rw [show dl 1 + dl (τ01 hk) = uA hk from rfl, sA_uA]

lemma sA_f2 : cv (sA hk) (f2 hk lam hlam) = f2 hk lam hlam := by
  rw [f2_eq, cv_smul_right, sA_e2]

lemma sA_aS : cv (sA hk) (aS k) = (1 / (2 * (k.factorial : ℂ))) • e2 hk lam hlam := by
  unfold sA aS
  rw [cv_smul_left, cv_smul_right, e2_eq, smul_smul]
  congr 1
  try ring

/-- `W = E s` -/
def Wv : Equiv.Perm (Fin (k + 1)) → ℂ := cv (EY lam) (sA hk)

/-- `V = f₂ s` -/
def Vv : Equiv.Perm (Fin (k + 1)) → ℂ := cv (f2 hk lam hlam) (sA hk)

lemma W_idem : cv (Wv hk lam) (Wv hk lam) = Wv hk lam := by
  unfold Wv
  calc cv (cv (EY lam) (sA hk)) (cv (EY lam) (sA hk))
      = cv (EY lam) (cv (cv (sA hk) (EY lam)) (sA hk)) := by
        rw [cv_assoc, cv_assoc]
    _ = cv (EY lam) (cv (cv (EY lam) (sA hk)) (sA hk)) := by rw [← EY_comm]
    _ = cv (cv (EY lam) (EY lam)) (cv (sA hk) (sA hk)) := by
        rw [cv_assoc, cv_assoc]
    _ = cv (EY lam) (sA hk) := by rw [EY_idem, sA_idem]

lemma V_idem : cv (Vv hk lam hlam) (Vv hk lam hlam) = Vv hk lam hlam := by
  unfold Vv
  calc cv (cv (f2 hk lam hlam) (sA hk)) (cv (f2 hk lam hlam) (sA hk))
      = cv (f2 hk lam hlam) (cv (cv (sA hk) (f2 hk lam hlam)) (sA hk)) := by
        rw [cv_assoc, cv_assoc]
    _ = cv (cv (f2 hk lam hlam) (f2 hk lam hlam)) (sA hk) := by
        rw [sA_f2, cv_assoc]
    _ = cv (f2 hk lam hlam) (sA hk) := by rw [f2_idem]

lemma WV_eq : cv (Wv hk lam) (Vv hk lam hlam) = Vv hk lam hlam := by
  unfold Wv Vv
  calc cv (cv (EY lam) (sA hk)) (cv (f2 hk lam hlam) (sA hk))
      = cv (EY lam) (cv (cv (sA hk) (f2 hk lam hlam)) (sA hk)) := by
        rw [cv_assoc, cv_assoc]
    _ = cv (cv (EY lam) (f2 hk lam hlam)) (sA hk) := by rw [sA_f2, cv_assoc]
    _ = cv (f2 hk lam hlam) (sA hk) := by rw [EY_f2]

lemma VW_eq : cv (Vv hk lam hlam) (Wv hk lam) = Vv hk lam hlam := by
  unfold Wv Vv
  calc cv (cv (f2 hk lam hlam) (sA hk)) (cv (EY lam) (sA hk))
      = cv (f2 hk lam hlam) (cv (cv (sA hk) (EY lam)) (sA hk)) := by
        rw [cv_assoc, cv_assoc]
    _ = cv (f2 hk lam hlam) (cv (EY lam) (cv (sA hk) (sA hk))) := by
        rw [← EY_comm, cv_assoc]
    _ = cv (cv (EY lam) (f2 hk lam hlam)) (sA hk) := by
        rw [sA_idem, ← cv_assoc, ← EY_comm]
    _ = cv (f2 hk lam hlam) (sA hk) := by rw [EY_f2]

lemma WmV_idem : cv (Wv hk lam - Vv hk lam hlam) (Wv hk lam - Vv hk lam hlam) =
    Wv hk lam - Vv hk lam hlam := by
  rw [cv_sub_left, cv_sub_right, cv_sub_right, W_idem, WV_eq, VW_eq, V_idem]
  abel

end F2

section Kappa

lemma sum_fix0 (m : ℕ) :
    (∑ w : Equiv.Perm (Fin (m + 1)), if w 0 = 0 then (1 : ℂ) else 0) = (m.factorial : ℂ) := by
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero]
  rw [Finset.sum_eq_single 0]
  · simp [Finset.card_univ, Fintype.card_perm]
  · intro p _ hp
    apply Finset.sum_eq_zero
    intro e _
    rw [if_neg hp]
  · simp

lemma sum_fix01 (m : ℕ) :
    (∑ w : Equiv.Perm (Fin (m + 1 + 1)), if w 0 = 1 ∧ w 1 = 0 then (1 : ℂ) else 0) =
      (m.factorial : ℂ) := by
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_one]
  rw [Finset.sum_eq_single 1]
  · have key : ∀ e : Equiv.Perm (Fin (m + 1)),
        Equiv.swap 0 1 (e 0).succ = 0 ↔ e 0 = 0 := by
      intro e
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
      constructor
      · intro h
        exact Fin.succ_injective _ (h.trans (Fin.succ_zero_eq_one).symm)
      · intro h
        rw [h, Fin.succ_zero_eq_one]
    try simp only [true_and]
    simp_rw [key]
    exact sum_fix0 m
  · intro p _ hp
    apply Finset.sum_eq_zero
    intro e _
    rw [if_neg]
    exact fun h => hp h.1
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma o1_eq_one (m : ℕ) (hk : 1 ≤ m + 1) : o1 hk = (1 : Fin (m + 1 + 1)) := by
  apply Fin.ext
  simp [o1]

variable {k d : ℕ} (hk : 1 ≤ k) (lam : Partition d (k + 1))
  (hlam : lam.val.rowLens = 2 :: List.replicate (k - 1) 1)

lemma e2_one : e2 hk lam hlam 1 = 1 := by
  simp only [e2, cj, mul_one, inv_mul_cancel]
  exact eY_one lam

lemma e2_sq : cv (e2 hk lam hlam) (e2 hk lam hlam) = κY lam • e2 hk lam hlam := by
  unfold e2
  rw [← cj_cv, eY_sq', cj_smul]

lemma hτ0 (x : Fin (k + 1)) : τ01 hk x = 0 ↔ x = o1 hk := by
  unfold τ01
  rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]

lemma sg_τ01 : sg (τ01 hk) = -1 := by
  simp [sg, τ01, Equiv.Perm.sign_swap (zero_ne_o1 hk)]

lemma e2_val (z : Equiv.Perm (Fin (k + 1))) :
    e2 hk lam hlam z = if z 0 = 0 then sg z else if z 0 = o1 hk then -sg z else 0 := by
  rw [e2_eq, cv_add_left, cv_dl_left, cv_dl_left]
  simp only [Pi.add_apply, inv_one, one_mul, τ01, Equiv.swap_inv]
  rw [show Equiv.swap 0 (o1 hk) = τ01 hk from rfl]
  simp only [bS]
  have hτm : (τ01 hk * z) 0 = 0 ↔ z 0 = o1 hk := by
    rw [Equiv.Perm.mul_apply]; exact hτ0 hk _
  have hne : o1 hk ≠ 0 := (zero_ne_o1 hk).symm
  have hne' : (0 : Fin (k + 1)) ≠ o1 hk := zero_ne_o1 hk
  by_cases h0 : z 0 = 0
  · have hn : ¬ (τ01 hk * z) 0 = 0 := by rw [hτm, h0]; exact zero_ne_o1 hk
    simp only [h0, hn, hne, hne', if_true, if_false, ↓reduceIte, add_zero]
  · by_cases h1 : z 0 = o1 hk
    · have hp : (τ01 hk * z) 0 = 0 := hτm.mpr h1
      simp only [h0, h1, hp, hne, hne', if_true, if_false, ↓reduceIte, zero_add]
      rw [sg_mul, sg_τ01]
      ring
    · have hn : ¬ (τ01 hk * z) 0 = 0 := fun h => h1 (hτm.mp h)
      simp only [h0, h1, hn, hne, hne', if_false, ↓reduceIte, add_zero]

lemma e2_term (w : Equiv.Perm (Fin (k + 1))) :
    e2 hk lam hlam w * e2 hk lam hlam w⁻¹ =
      (if w 0 = 0 then 1 else 0) + (if w 0 = o1 hk ∧ w (o1 hk) = 0 then 1 else 0) := by
  rw [e2_val, e2_val]
  have hinv0 : w⁻¹ 0 = 0 ↔ w 0 = 0 := by rw [Equiv.Perm.inv_eq_iff_eq]; exact eq_comm
  have hinv1 : w⁻¹ 0 = o1 hk ↔ w (o1 hk) = 0 := by
    rw [Equiv.Perm.inv_eq_iff_eq]; exact eq_comm
  have hss : sg w * sg w = 1 := sgc_mul_self w
  have hne : o1 hk ≠ 0 := (zero_ne_o1 hk).symm
  have hne' : (0 : Fin (k + 1)) ≠ o1 hk := zero_ne_o1 hk
  by_cases h0 : w 0 = 0
  · have h0' : w⁻¹ 0 = 0 := hinv0.mpr h0
    have hc : ¬ (w 0 = o1 hk ∧ w (o1 hk) = 0) := fun h => zero_ne_o1 hk (h0 ▸ h.1)
    simp only [h0, h0', hne, hne', false_and, if_true, if_false, ↓reduceIte, add_zero, sg_inv]
    linear_combination hss
  · have hn0 : ¬ w⁻¹ 0 = 0 := fun h => h0 (hinv0.mp h)
    by_cases h1 : w 0 = o1 hk
    · by_cases h2 : w (o1 hk) = 0
      · have h2' : w⁻¹ 0 = o1 hk := hinv1.mpr h2
        have hc : w 0 = o1 hk ∧ w (o1 hk) = 0 := ⟨h1, h2⟩
        simp only [h0, hn0, h2', h1, h2, hne, hne', if_true, if_false, ↓reduceIte, zero_add,
          and_self, sg_inv]
        linear_combination hss
      · have h2' : ¬ w⁻¹ 0 = o1 hk := fun h => h2 (hinv1.mp h)
        have hc : ¬ (w 0 = o1 hk ∧ w (o1 hk) = 0) := fun h => h2 h.2
        simp only [h0, hn0, h2', hc, h1, h2, hne, hne', if_false, if_true, ↓reduceIte, add_zero,
          and_false]
        try ring
    · have hc : ¬ (w 0 = o1 hk ∧ w (o1 hk) = 0) := fun h => h1 h.1
      simp only [h0, h1, hc, hne, hne', if_false, ↓reduceIte, add_zero, false_and]
      try ring

include hlam in
lemma kappa_sum : κY lam = ∑ w : Equiv.Perm (Fin (k + 1)),
    ((if w 0 = 0 then (1 : ℂ) else 0) + (if w 0 = o1 hk ∧ w (o1 hk) = 0 then 1 else 0)) := by
  have h := congrFun (e2_sq hk lam hlam) 1
  simp only [cv, Pi.smul_apply, smul_eq_mul, e2_one, mul_one] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro w _
  exact e2_term hk lam hlam w

include hk hlam in
lemma kappa_val : κY lam = (k.factorial : ℂ) + ((k - 1).factorial : ℂ) := by
  rw [kappa_sum hk lam hlam, Finset.sum_add_distrib, sum_fix0 k]
  congr 1
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [o1_eq_one m hk, sum_fix01 m]
  simp

end Kappa

section WeqV

variable {k d : ℕ} (hk : 1 ≤ k) (lam : Partition d (k + 1))
  (hlam : lam.val.rowLens = 2 :: List.replicate (k - 1) 1)

/-- the class function `x ↦ Σ_h e(h⁻¹ x h)` -/
def Gc (x : Equiv.Perm (Fin (k + 1))) : ℂ := ∑ h : Equiv.Perm (Fin (k + 1)), eY lam (h⁻¹ * x * h)

lemma Gc_conj (g x : Equiv.Perm (Fin (k + 1))) : Gc lam (g * x * g⁻¹) = Gc lam x := by
  unfold Gc
  rw [← Equiv.sum_comp (Equiv.mulLeft g)]
  apply Finset.sum_congr rfl
  intro h _
  simp only [Equiv.coe_mulLeft]
  congr 1
  group

lemma swap_class {M : Type*} (F : Equiv.Perm (Fin (k + 1)) → M)
    (hF : ∀ (π : Equiv.Perm (Fin (k + 1))) (a b : Fin (k + 1)),
      F (Equiv.swap (π a) (π b)) = F (Equiv.swap a b))
    {i j : Fin (k + 1)} (hij : i ≠ j) : F (Equiv.swap i j) = F (Equiv.swap 0 (o1 hk)) := by
  have h01 : (0 : Fin (k + 1)) ≠ o1 hk := zero_ne_o1 hk
  have hj'0 : Equiv.swap 0 i j ≠ 0 := by
    intro h
    apply hij
    have : Equiv.swap 0 i j = Equiv.swap 0 i i := by rw [h, Equiv.swap_apply_right]
    exact ((Equiv.swap 0 i).injective this).symm
  have step1 := hF (Equiv.swap 0 i) i j
  rw [Equiv.swap_apply_right] at step1
  have step2 := hF (Equiv.swap (o1 hk) (Equiv.swap 0 i j)) 0 (Equiv.swap 0 i j)
  rw [Equiv.swap_apply_of_ne_of_ne h01 hj'0.symm, Equiv.swap_apply_right] at step2
  rw [← step1, ← step2]

lemma Gc_tau : ((k : ℂ) + 1) * (k : ℂ) * Gc lam (τ01 hk) =
    (((k + 1).factorial : ℕ) : ℂ) * cE lam := by
  have h1 : (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
      if i = j then (0 : ℂ) else Gc lam (Equiv.swap i j)) =
      ((k : ℂ) + 1) * (k : ℂ) * Gc lam (τ01 hk) := by
    have e : ∀ i j : Fin (k + 1), (if i = j then (0 : ℂ) else Gc lam (Equiv.swap i j)) =
        if i = j then (0 : ℂ) else Gc lam (τ01 hk) := by
      intro i j
      by_cases h : i = j
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]
        exact swap_class hk (Gc lam) (fun π a b => by rw [Equiv.swap_apply_apply, Gc_conj]) h
    simp_rw [e]
    rw [sum_ne_const]
    push_cast
    ring
  have h2 : (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
      if i = j then (0 : ℂ) else Gc lam (Equiv.swap i j)) =
      (((k + 1).factorial : ℕ) : ℂ) * cE lam := by
    unfold Gc
    have e : ∀ i j : Fin (k + 1), (if i = j then (0 : ℂ) else
        ∑ h : Equiv.Perm (Fin (k + 1)), eY lam (h⁻¹ * Equiv.swap i j * h)) =
        ∑ h : Equiv.Perm (Fin (k + 1)),
          (if i = j then (0 : ℂ) else eY lam (Equiv.swap (h⁻¹ i) (h⁻¹ j))) := by
      intro i j
      by_cases hij : i = j
      · simp [hij]
      · rw [if_neg hij]
        apply Finset.sum_congr rfl
        intro h _
        rw [if_neg hij, Equiv.swap_apply_apply, inv_inv]
    simp_rw [e]
    have e2 : ∀ h : Equiv.Perm (Fin (k + 1)), (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        if i = j then (0 : ℂ) else eY lam (Equiv.swap (h⁻¹ i) (h⁻¹ j))) = cE lam := by
      intro h
      unfold cE
      rw [← Equiv.sum_comp h]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Equiv.sum_comp h]
      apply Finset.sum_congr rfl
      intro j _
      have hi : h⁻¹ (h i) = i := by simp
      have hj : h⁻¹ (h j) = j := by simp
      rw [hi, hj]
      by_cases hij : i = j
      · rw [if_pos hij, if_pos (by rw [hij])]
      · rw [if_neg hij, if_neg (fun h' => hij (h.injective h'))]
    calc (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), ∑ h : Equiv.Perm (Fin (k + 1)),
          (if i = j then (0 : ℂ) else eY lam (Equiv.swap (h⁻¹ i) (h⁻¹ j))))
        = ∑ i : Fin (k + 1), ∑ h : Equiv.Perm (Fin (k + 1)), ∑ j : Fin (k + 1),
          (if i = j then (0 : ℂ) else eY lam (Equiv.swap (h⁻¹ i) (h⁻¹ j))) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ h : Equiv.Perm (Fin (k + 1)), ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
          (if i = j then (0 : ℂ) else eY lam (Equiv.swap (h⁻¹ i) (h⁻¹ j))) := Finset.sum_comm
      _ = ∑ h : Equiv.Perm (Fin (k + 1)), cE lam := Finset.sum_congr rfl (fun h _ => e2 h)
      _ = (((k + 1).factorial : ℕ) : ℂ) * cE lam := by
          simp [Finset.card_univ, Fintype.card_perm]
  rw [← h1, h2]

lemma fY_apply (z : Equiv.Perm (Fin (k + 1))) : fY lam z = (κY lam)⁻¹ * eY lam z := rfl

lemma EY_one_val : EY lam 1 =
    (κY lam)⁻¹ * (κY lam)⁻¹ * (((k + 1).factorial : ℕ) : ℂ) := by
  simp only [EY, mul_one, inv_mul_cancel, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, fY_one]
  ring

lemma EY_tau_val : EY lam (τ01 hk) = (κY lam)⁻¹ * (κY lam)⁻¹ * Gc lam (τ01 hk) := by
  simp only [EY, fY_one, fY_apply, Gc, eY_one]
  rw [← Finset.mul_sum]
  ring

lemma cv_sA_one (x : Equiv.Perm (Fin (k + 1)) → ℂ) :
    cv x (sA hk) 1 = (1 / 2 : ℂ) * (x 1 + x (τ01 hk)) := by
  unfold sA uA
  rw [cv_smul_right, cv_add_right, cv_dl_right, cv_dl_right]
  simp [τ01, Equiv.swap_inv]

lemma W_one : Wv hk lam 1 = (1 / 2 : ℂ) * (EY lam 1 + EY lam (τ01 hk)) := by
  unfold Wv
  exact cv_sA_one hk (EY lam)

lemma V_one : Vv hk lam hlam 1 = (κY lam)⁻¹ := by
  unfold Vv
  rw [cv_sA_one, f2_eq]
  simp only [Pi.smul_apply, smul_eq_mul, e2_one]
  rw [e2_val]
  have h1 : ¬ (τ01 hk) 0 = 0 := by
    rw [hτ0]; exact zero_ne_o1 hk
  have h2 : (τ01 hk) 0 = o1 hk := by simp [τ01]
  rw [if_neg h1, if_pos h2, sg_τ01]
  ring

include hk hlam in
lemma cE_val : cE lam = 2 + (k : ℂ) - (k : ℂ) ^ 2 := by
  rw [cE_eq]
  exact (sum_cells lam (fun c => (((lam.val.rowLen c.1 : ℕ) : ℂ) -
    ((lam.val.colLen c.2 : ℕ) : ℂ)))).trans (shape_sum hk lam hlam)

lemma WmV_one : (Wv hk lam - Vv hk lam hlam) 1 = 0 := by
  rw [Pi.sub_apply, W_one hk lam, V_one, EY_one_val, EY_tau_val]
  have hG := Gc_tau hk lam
  rw [cE_val hk lam hlam] at hG
  have hκ := kappa_val hk lam hlam
  have hκ0 := κY_ne lam
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hf1 : ((m + 1 + 1).factorial : ℂ) = ((m : ℂ) + 2) * ((m : ℂ) + 1) * (m.factorial : ℂ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hf2 : ((m + 1).factorial : ℂ) = ((m : ℂ) + 1) * (m.factorial : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf3 : ((m + 1 - 1).factorial : ℂ) = (m.factorial : ℂ) := by simp
  rw [hf2, hf3] at hκ
  rw [hf1] at hG ⊢
  have hm1 : ((m : ℂ) + 1 + 1) * ((m : ℂ) + 1) ≠ 0 := by
    have a : ((m : ℂ) + 1 + 1) ≠ 0 := by exact_mod_cast (show m + 1 + 1 ≠ 0 by omega)
    have b : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
    exact mul_ne_zero a b
  have hGv : Gc lam (τ01 hk) = (m.factorial : ℂ) * (2 - (m : ℂ) - (m : ℂ) ^ 2) := by
    apply mul_left_cancel₀ hm1
    push_cast at hG
    linear_combination hG
  rw [hGv]
  rw [hκ] at hκ0 ⊢
  field_simp
  ring

lemma W_eq_V : Wv hk lam = Vv hk lam hlam := by
  have h := idem_zero _ (WmV_idem hk lam hlam) (WmV_one hk lam hlam)
  exact sub_eq_zero.mp h

include hlam in
lemma WaW : cv (cv (Wv hk lam) (aS k)) (Wv hk lam) =
    (κY lam / (2 * (k.factorial : ℂ))) • Wv hk lam := by
  rw [W_eq_V hk lam hlam]
  unfold Vv
  calc cv (cv (cv (f2 hk lam hlam) (sA hk)) (aS k)) (cv (f2 hk lam hlam) (sA hk))
      = cv (f2 hk lam hlam) (cv (cv (sA hk) (aS k)) (cv (f2 hk lam hlam) (sA hk))) := by
        simp only [cv_assoc]
    _ = (κY lam / (2 * (k.factorial : ℂ))) •
          cv (f2 hk lam hlam) (cv (f2 hk lam hlam) (cv (f2 hk lam hlam) (sA hk))) := by
        rw [sA_aS hk lam hlam, e2_f2 hk lam hlam, smul_smul, cv_smul_left, cv_smul_right]
        congr 1
        ring
    _ = (κY lam / (2 * (k.factorial : ℂ))) • cv (f2 hk lam hlam) (sA hk) := by
        rw [← cv_assoc (f2 hk lam hlam) (f2 hk lam hlam), f2_idem, ← cv_assoc, f2_idem]

end WeqV

section V0anti

variable {k d : ℕ}

lemma P_mulVec (n : ℕ) (π : Equiv.Perm (Fin n)) (v : (Fin n → Fin d) → ℂ) (y : Fin n → Fin d) :
    (tensorPermutation d n π *ᵥ v) y = v (y ∘ π) := by
  simp only [Matrix.mulVec, dotProduct, tensorPermutation, Matrix.of_apply]
  rw [Finset.sum_eq_single (y ∘ π)]
  · rw [if_pos]
    · ring
    · funext i; simp
  · intro x _ hx
    rw [if_neg]
    · ring
    · intro h
      apply hx
      rw [h]
      funext i; simp
  · simp

lemma Ecfg_comp (hkd : k ≤ d) (hk : 1 ≤ k) (τ π' : Equiv.Perm (Fin k)) :
    Ecfg hkd hk τ ∘ (Equiv.Perm.decomposeFin.symm ((0 : Fin (k + 1)), π')) =
      Ecfg hkd hk (τ * π') := by
  funext i
  refine Fin.cases ?_ (fun c => ?_) i
  · simp only [Function.comp_apply, Equiv.Perm.decomposeFin_symm_apply_zero]
    rw [Ecfg_zero, Ecfg_zero]
  · simp only [Function.comp_apply, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self,
      Equiv.refl_apply, Ecfg_succ]
    rfl

lemma v0_perm (hkd : k ≤ d) (hk : 1 ≤ k) (π : Equiv.Perm (Fin (k + 1))) (h0 : π 0 = 0) :
    tensorPermutation d (k + 1) π *ᵥ v0f k d = sg π • v0f k d := by
  obtain ⟨⟨p, π'⟩, rfl⟩ : ∃ q, Equiv.Perm.decomposeFin.symm q = π :=
    ⟨Equiv.Perm.decomposeFin π, by simp⟩
  have hp : p = 0 := by
    rw [Equiv.Perm.decomposeFin_symm_apply_zero] at h0
    exact h0
  subst hp
  have hsg : sg (Equiv.Perm.decomposeFin.symm ((0 : Fin (k + 1)), π')) = sgc π' := by
    simp [sg, sgc, Equiv.Perm.decomposeFin.symm_sign]
  rw [hsg]
  funext y
  rw [P_mulVec, Pi.smul_apply, smul_eq_mul]
  have hv := congrFun (v0_eq hkd hk)
  simp only [v0f] at hv ⊢
  rw [hv, hv, Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.mulRight π')]
  apply Finset.sum_congr rfl
  intro τ _
  have hinj : (y ∘ (Equiv.Perm.decomposeFin.symm ((0 : Fin (k + 1)), π')) =
      Ecfg hkd hk τ ∘ (Equiv.Perm.decomposeFin.symm ((0 : Fin (k + 1)), π'))) ↔
      y = Ecfg hkd hk τ := by
    constructor
    · intro h
      funext i
      have := congrFun h ((Equiv.Perm.decomposeFin.symm ((0 : Fin (k + 1)), π')).symm i)
      simpa using this
    · intro h; rw [h]
  have hiff : (y ∘ (Equiv.Perm.decomposeFin.symm ((0 : Fin (k + 1)), π')) =
      Ecfg hkd hk ((Equiv.mulRight π') τ)) ↔ y = Ecfg hkd hk τ := by
    rw [Equiv.coe_mulRight, ← Ecfg_comp hkd hk τ π']
    exact hinj
  by_cases h : y = Ecfg hkd hk τ
  · rw [if_pos (hiff.mpr h), if_pos h]
    simp only [Equiv.coe_mulRight, sgc, Equiv.Perm.sign_mul]
    push_cast
    ring
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, mul_zero]

lemma antisym_v0 (hkd : k ≤ d) (hk : 1 ≤ k) :
    antisymOn d (S9 k) *ᵥ v0f k d = v0f k d := by
  rw [← Tm_aS, aS, Tm_smul', Tm, Matrix.smul_mulVec, Matrix.sum_mulVec]
  have e : ∀ π : Equiv.Perm (Fin (k + 1)), (bS k π • tensorPermutation d (k + 1) π) *ᵥ v0f k d =
      (if π 0 = 0 then (1 : ℂ) else 0) • v0f k d := by
    intro π
    rw [Matrix.smul_mulVec]
    by_cases h : π 0 = 0
    · rw [v0_perm hkd hk π h, smul_smul, if_pos h]
      simp only [bS, if_pos h]
      rw [show sg π * sg π = 1 from sgc_mul_self π]
    · simp [bS, h]
  simp_rw [e]
  rw [← Finset.sum_smul, sum_fix0 k, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero k), one_smul]

end V0anti

section Ops9

variable {k d : ℕ} (hk : 1 ≤ k) (lam : Partition d (k + 1))
  (hlam : lam.val.rowLens = 2 :: List.replicate (k - 1) 1)

lemma Tm_W : Tm d (Wv hk lam) = isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk) := by
  unfold Wv
  rw [Tm_cv, ← iso_eq, Tm_sA]

include hlam in
lemma Q_anti_Q : (isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk)) *
    antisymOn d (S9 k) * (isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk)) =
      (κY lam / (2 * (k.factorial : ℂ))) •
        (isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk)) := by
  rw [← Tm_W, ← Tm_aS, ← Tm_cv, ← Tm_cv, WaW hk lam hlam, Tm_smul']

lemma sym_comm : symPair d (0 : Fin (k + 1)) (o1 hk) * isotypicProjector lam =
    isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk) := by
  rw [symPair_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, iso_comm]

lemma sym_idem : symPair d (0 : Fin (k + 1)) (o1 hk) * symPair d (0 : Fin (k + 1)) (o1 hk) =
    symPair d (0 : Fin (k + 1)) (o1 hk) := by
  rw [← Tm_sA, ← Tm_cv, sA_idem]

lemma sym_herm : (symPair d (0 : Fin (k + 1)) (o1 hk))ᴴ = symPair d (0 : Fin (k + 1)) (o1 hk) := by
  rw [symPair_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    T_herm, Equiv.swap_inv]
  congr 1
  simp

include hk hlam in
lemma c9_val : κY lam / (2 * (k.factorial : ℂ)) = ((((k : ℝ) + 1) / (2 * k) : ℝ) : ℂ) := by
  rw [kappa_val hk lam hlam]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hf2 : ((m + 1).factorial : ℂ) = ((m : ℂ) + 1) * (m.factorial : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf3 : ((m + 1 - 1).factorial : ℂ) = (m.factorial : ℂ) := by simp
  rw [hf2, hf3]
  have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
  push_cast
  field_simp
  try ring

include hlam in
/-- the core of Lemma 9 (ii) -/
lemma trace_anti_core (ρ : Op (k + 1) d) (hH : ρᴴ = ρ)
    (hiso : isotypicProjector lam * ρ * isotypicProjector lam = ρ)
    (hs : symPair d (0 : Fin (k + 1)) (o1 hk) * ρ = ρ) :
    (antisymOn d (S9 k) * ρ).trace =
      (κY lam / (2 * (k.factorial : ℂ))) * ρ.trace := by
  have hρs : ρ * symPair d (0 : Fin (k + 1)) (o1 hk) = ρ := by
    have := congrArg Matrix.conjTranspose hs
    rw [Matrix.conjTranspose_mul, hH, sym_herm] at this
    exact this
  obtain ⟨Q, hQ⟩ : ∃ Q : Op (k + 1) d,
      Q = isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk) := ⟨_, rfl⟩
  have hQρQ : Q * ρ * Q = ρ := by
    rw [hQ]
    calc isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk) * ρ *
          (isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk))
        = isotypicProjector lam * (symPair d (0 : Fin (k + 1)) (o1 hk) * ρ) *
            isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk) := by
          simp only [Matrix.mul_assoc]
      _ = ρ := by rw [hs, hiso, hρs]
  have hQQ : Q * Q = Q := by
    rw [hQ]
    calc isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk) *
          (isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk))
        = isotypicProjector lam * (symPair d (0 : Fin (k + 1)) (o1 hk) * isotypicProjector lam) *
            symPair d (0 : Fin (k + 1)) (o1 hk) := by simp only [Matrix.mul_assoc]
      _ = isotypicProjector lam * (isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk)) *
            symPair d (0 : Fin (k + 1)) (o1 hk) := by rw [sym_comm]
      _ = (isotypicProjector lam * isotypicProjector lam) *
            (symPair d (0 : Fin (k + 1)) (o1 hk) * symPair d (0 : Fin (k + 1)) (o1 hk)) := by
          simp only [Matrix.mul_assoc]
      _ = isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk) := by
          rw [iso_idem, sym_idem]
  have hcore : Q * antisymOn d (S9 k) * Q = (κY lam / (2 * (k.factorial : ℂ))) • Q := by
    rw [hQ]
    exact Q_anti_Q hk lam hlam
  calc (antisymOn d (S9 k) * ρ).trace
      = (antisymOn d (S9 k) * (Q * ρ * Q)).trace := by rw [hQρQ]
    _ = (Q * antisymOn d (S9 k) * Q * ρ).trace := by
        rw [show antisymOn d (S9 k) * (Q * ρ * Q) = (antisymOn d (S9 k) * Q * ρ) * Q by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
    _ = (κY lam / (2 * (k.factorial : ℂ))) * (Q * ρ).trace := by
        rw [hcore, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    _ = (κY lam / (2 * (k.factorial : ℂ))) * ρ.trace := by
        congr 1
        calc (Q * ρ).trace = (Q * (Q * ρ * Q)).trace := by rw [hQρQ]
          _ = ((Q * Q) * ρ * Q).trace := by simp only [Matrix.mul_assoc]
          _ = (Q * ρ * Q).trace := by rw [hQQ]
          _ = ρ.trace := by rw [hQρQ]

end Ops9

section Layout

variable (μ : YoungDiagram)

lemma colOffset_zero : colOffset μ 0 = 0 := by simp [colOffset]

lemma colOffset_succ (c : ℕ) : colOffset μ (c + 1) = colOffset μ c + μ.colLen c := by
  simp [colOffset, Finset.sum_range_succ]

lemma colOffset_mono {a b : ℕ} (h : a ≤ b) : colOffset μ a ≤ colOffset μ b := by
  unfold colOffset
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

lemma colLen_pos {c : ℕ} (h : c < μ.rowLen 0) : 0 < μ.colLen c := by
  have : (0, c) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr h
  exact YoungDiagram.mem_iff_lt_colLen.mp this

lemma colOffset_rowLen : colOffset μ (μ.rowLen 0) = μ.card := by
  unfold colOffset YoungDiagram.card
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : ℕ × ℕ => x.2) (t := Finset.range (μ.rowLen 0))]
  · apply Finset.sum_congr rfl
    intro c _
    rw [YoungDiagram.colLen_eq_card]
    rfl
  · intro x hx
    have hx' : x ∈ μ := hx
    have h0 : (0, x.2) ∈ μ := μ.up_left_mem (Nat.zero_le _) le_rfl hx'
    exact Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_rowLen.mp h0)

lemma colOf_spec {p : ℕ} (hp : p < μ.card) :
    colOffset μ (colOf μ p) ≤ p ∧ p < colOffset μ (colOf μ p + 1) ∧ colOf μ p < μ.rowLen 0 := by
  have hex : ∃ c, p < colOffset μ (c + 1) := by
    refine ⟨μ.rowLen 0, ?_⟩
    have := colOffset_mono μ (Nat.le_add_right (μ.rowLen 0) 1)
    rw [colOffset_rowLen] at this
    omega
  classical
  set m := Nat.find hex with hm
  have hspec : p < colOffset μ (m + 1) := Nat.find_spec hex
  have hmin : ∀ c, c < m → colOffset μ (c + 1) ≤ p := by
    intro c hc
    have := Nat.find_min hex hc
    omega
  have hL : 0 < μ.rowLen 0 := by
    by_contra h
    push Not at h
    have h0 : μ.rowLen 0 = 0 := by omega
    have := colOffset_rowLen μ
    rw [h0, colOffset_zero] at this
    omega
  have hmL : m < μ.rowLen 0 := by
    have h1 : p < colOffset μ ((μ.rowLen 0 - 1) + 1) := by
      rw [Nat.sub_add_cancel hL, colOffset_rowLen]; exact hp
    have := Nat.find_min' hex h1
    omega
  have hiff : ∀ c, c < μ.rowLen 0 → (colOffset μ (c + 1) ≤ p ↔ c < m) := by
    intro c _
    constructor
    · intro h
      by_contra h'
      push Not at h'
      have := colOffset_mono μ (show m + 1 ≤ c + 1 by omega)
      omega
    · intro h; exact hmin c h
  have hcol : colOf μ p = m := by
    unfold colOf
    rw [Finset.filter_congr (fun c hc => hiff c (Finset.mem_range.mp hc))]
    have : (Finset.range (μ.rowLen 0)).filter (fun c => c < m) = Finset.range m := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [this, Finset.card_range]
  rw [hcol]
  refine ⟨?_, hspec, hmL⟩
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · rw [h0, colOffset_zero]; exact Nat.zero_le _
  · have := hmin (m - 1) (by omega)
    rwa [Nat.sub_add_cancel hpos] at this

lemma rowOf_lt {p : ℕ} (hp : p < μ.card) : rowOf μ p < μ.colLen (colOf μ p) := by
  obtain ⟨h1, h2, _⟩ := colOf_spec μ hp
  rw [colOffset_succ] at h2
  unfold rowOf
  omega

lemma lay_mem {p : ℕ} (hp : p < μ.card) : (rowOf μ p, colOf μ p) ∈ μ :=
  YoungDiagram.mem_iff_lt_colLen.mpr (rowOf_lt μ hp)

lemma lay_inj {p q : ℕ} (hp : p < μ.card) (hq : q < μ.card)
    (h1 : rowOf μ p = rowOf μ q) (h2 : colOf μ p = colOf μ q) : p = q := by
  obtain ⟨hp1, _, _⟩ := colOf_spec μ hp
  obtain ⟨hq1, _, _⟩ := colOf_spec μ hq
  unfold rowOf at h1
  rw [h2] at hp1 h1
  omega

end Layout

lemma pinv_l {n : ℕ} (f : Equiv.Perm (Fin n)) (x : Fin n) : f (f⁻¹ x) = x := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

lemma pinv_r {n : ℕ} (f : Equiv.Perm (Fin n)) (x : Fin n) : f⁻¹ (f x) = x := by
  rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

section Tab4

variable {d n : ℕ} (lam : Partition d n)

lemma card_eq' : lam.val.card = n := lam.property.1

/-- the column layout as a map into the cells -/
def layF (p : Fin n) : lam.val.cells :=
  ⟨(rowOf lam.val p.val, colOf lam.val p.val),
    lay_mem lam.val (by rw [card_eq' lam]; exact p.isLt)⟩

lemma layF_inj : Function.Injective (layF lam) := by
  intro p q h
  have h' := congrArg Subtype.val h
  simp only [layF, Prod.mk.injEq] at h'
  exact Fin.ext (lay_inj lam.val (by rw [card_eq' lam]; exact p.isLt)
    (by rw [card_eq' lam]; exact q.isLt) h'.1 h'.2)

lemma layF_bij : Function.Bijective (layF lam) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨layF_inj lam, ?_⟩
  rw [Fintype.card_fin, Fintype.card_coe]
  exact (card_eq' lam).symm

/-- the column layout as an equivalence -/
def layE : Fin n ≃ lam.val.cells := Equiv.ofBijective (layF lam) (layF_bij lam)

/-- the permutation carrying the numbering of `cellNumbering` to the column layout -/
def g4 : Equiv.Perm (Fin n) := (cellNumbering lam).symm.trans (layE lam).symm

lemma g4_cell (i : Fin n) :
    ((cellNumbering lam).symm i).val = (rowOf lam.val (g4 lam i).val, colOf lam.val (g4 lam i).val) := by
  have : layE lam (g4 lam i) = (cellNumbering lam).symm i := by
    simp [g4]
  rw [← this]
  rfl

lemma rw_g4 (i : Fin n) : rw' lam i = rowOf lam.val (g4 lam i).val := by
  unfold rw'; rw [g4_cell]

lemma cl_g4 (i : Fin n) : cl lam i = colOf lam.val (g4 lam i).val := by
  unfold cl; rw [g4_cell]

/-- the row symmetrizer of the column layout -/
def a4 : Equiv.Perm (Fin n) → ℂ := fun z => if z ∈ rowStab n lam.val then 1 else 0

/-- the signed column antisymmetrizer of the column layout -/
def b4 : Equiv.Perm (Fin n) → ℂ := fun z => if z ∈ colStab n lam.val then sg z else 0

lemma conj_mem_R (z : Equiv.Perm (Fin n)) :
    (g4 lam)⁻¹ * z * g4 lam ∈ rowPermutations lam ↔ z ∈ rowStab n lam.val := by
  rw [mem_R]
  simp only [rowStab, Finset.mem_filter, Finset.mem_univ, true_and, rw_g4, Equiv.Perm.mul_apply,
    pinv_l]
  constructor
  · intro h p
    have := h ((g4 lam).symm p)
    simpa using this
  · intro h i
    exact h _

lemma conj_mem_C (z : Equiv.Perm (Fin n)) :
    (g4 lam)⁻¹ * z * g4 lam ∈ columnPermutations lam ↔ z ∈ colStab n lam.val := by
  rw [mem_C]
  simp only [colStab, Finset.mem_filter, Finset.mem_univ, true_and, cl_g4, Equiv.Perm.mul_apply,
    pinv_l]
  constructor
  · intro h p
    have := h ((g4 lam).symm p)
    simpa using this
  · intro h i
    exact h _

lemma cj_aY4 : cj (g4 lam) (aY lam) = a4 lam := by
  funext z
  simp only [cj, aY, a4]
  by_cases h : z ∈ rowStab n lam.val
  · rw [if_pos ((conj_mem_R lam z).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((conj_mem_R lam z).mp h')), if_neg h]

lemma cj_bY4 : cj (g4 lam) (bY lam) = b4 lam := by
  funext z
  simp only [cj, bY, b4]
  have hsg : sg ((g4 lam)⁻¹ * z * g4 lam) = sg z := by
    have h2 : sg (g4 lam) * sg (g4 lam) = 1 := sgc_mul_self _
    rw [sg_mul, sg_mul, sg_inv]
    linear_combination (sg z) * h2
  by_cases h : z ∈ colStab n lam.val
  · rw [if_pos ((conj_mem_C lam z).mpr h), if_pos h, hsg]
  · rw [if_neg (fun h' => h ((conj_mem_C lam z).mp h')), if_neg h]

/-- the Young symmetrizer of the column layout -/
def e4 : Equiv.Perm (Fin n) → ℂ := cj (g4 lam) (eY lam)

lemma e4_eq : e4 lam = cv (a4 lam) (b4 lam) := by
  unfold e4 eY
  rw [cj_cv, cj_aY4, cj_bY4]

lemma e4_sq : cv (e4 lam) (e4 lam) = κY lam • e4 lam := by
  unfold e4
  rw [← cj_cv, eY_sq', cj_smul]

lemma EY_e4 : cv (EY lam) (e4 lam) = e4 lam := by
  unfold e4
  conv_lhs => rw [← cj_EY lam (g4 lam)]
  rw [← cj_cv]
  congr 1
  have h := EY_fY lam
  have : eY lam = κY lam • fY lam := by
    simp only [fY, smul_smul, mul_inv_cancel₀ (κY_ne lam), one_smul]
  rw [this, cv_smul_right, h]

lemma cj_cj (g h : Equiv.Perm (Fin n)) (x : Equiv.Perm (Fin n) → ℂ) :
    cj g (cj h x) = cj (g * h) x := by
  funext z
  simp only [cj, mul_inv_rev]
  congr 1
  try group

lemma cj_one (x : Equiv.Perm (Fin n) → ℂ) : cj 1 x = x := by
  funext z; simp [cj]

lemma abx4 (x : Equiv.Perm (Fin n) → ℂ) :
    ∃ c : ℂ, cv (cv (a4 lam) x) (b4 lam) = c • e4 lam := by
  obtain ⟨c, hc⟩ := abx lam (cj (g4 lam)⁻¹ x)
  refine ⟨c, ?_⟩
  have := congrArg (cj (g4 lam)) hc
  rw [cj_cv, cj_cv, cj_aY4, cj_bY4, cj_cj, mul_inv_cancel, cj_one, cj_smul] at this
  exact this

/-- the anti-involution `x ↦ (g ↦ x g⁻¹)` -/
def rv (x : Equiv.Perm (Fin n) → ℂ) : Equiv.Perm (Fin n) → ℂ := fun z => x z⁻¹

lemma rv_rv (x : Equiv.Perm (Fin n) → ℂ) : rv (rv x) = x := by
  funext z; simp [rv]

lemma rv_cv (x y : Equiv.Perm (Fin n) → ℂ) : rv (cv x y) = cv (rv y) (rv x) := by
  funext z
  simp only [rv, cv]
  rw [← Equiv.sum_comp (Equiv.mulLeft z⁻¹)]
  apply Finset.sum_congr rfl
  intro u _
  simp only [Equiv.coe_mulLeft, mul_inv_rev, inv_inv, mul_inv_cancel_right]
  ring

lemma rv_smul (c : ℂ) (x : Equiv.Perm (Fin n) → ℂ) : rv (c • x) = c • rv x := by
  funext z; simp [rv]

lemma rv_a4 : rv (a4 lam) = a4 lam := by
  funext z
  simp only [rv, a4, rowStab, Finset.mem_filter, Finset.mem_univ, true_and]
  have : (∀ p, rowOf lam.val (z⁻¹ p).val = rowOf lam.val p.val) ↔
      (∀ p, rowOf lam.val (z p).val = rowOf lam.val p.val) := by
    constructor
    · intro h p
      have := h (z p)
      simp only [pinv_r] at this
      exact this.symm
    · intro h p
      have := h (z⁻¹ p)
      simp only [pinv_l] at this
      exact this.symm
  simp only [this]

lemma rv_b4 : rv (b4 lam) = b4 lam := by
  funext z
  simp only [rv, b4, colStab, Finset.mem_filter, Finset.mem_univ, true_and, sg_inv]
  have : (∀ p, colOf lam.val (z⁻¹ p).val = colOf lam.val p.val) ↔
      (∀ p, colOf lam.val (z p).val = colOf lam.val p.val) := by
    constructor
    · intro h p
      have := h (z p)
      simp only [pinv_r] at this
      exact this.symm
    · intro h p
      have := h (z⁻¹ p)
      simp only [pinv_l] at this
      exact this.symm
  simp only [this]

lemma rv_EY : rv (EY lam) = EY lam := by
  funext z
  simp only [rv]
  have hc : IsConj z z⁻¹ := by
    rw [Equiv.Perm.isConj_iff_cycleType_eq, Equiv.Perm.cycleType_inv]
  obtain ⟨c, hc⟩ := isConj_iff.mp hc
  rw [← hc, EY_conj]

/-- `y = b a`, the Young symmetrizer in the other order -/
def y4 : Equiv.Perm (Fin n) → ℂ := cv (b4 lam) (a4 lam)

lemma y4_rv : y4 lam = rv (e4 lam) := by
  rw [e4_eq, rv_cv, rv_a4, rv_b4]
  rfl

lemma y4_sq : cv (y4 lam) (y4 lam) = κY lam • y4 lam := by
  rw [y4_rv, ← rv_cv, e4_sq, rv_smul]

lemma y4_mid (x : Equiv.Perm (Fin n) → ℂ) :
    ∃ c : ℂ, cv (cv (y4 lam) x) (y4 lam) = c • y4 lam := by
  obtain ⟨c, hc⟩ := abx4 lam x
  refine ⟨c * κY lam, ?_⟩
  have : cv (cv (y4 lam) x) (y4 lam) =
      cv (b4 lam) (cv (cv (cv (a4 lam) x) (b4 lam)) (a4 lam)) := by
    unfold y4
    simp only [cv_assoc]
  rw [this, hc, e4_eq, cv_smul_left, cv_smul_right]
  rw [show cv (b4 lam) (cv (cv (a4 lam) (b4 lam)) (a4 lam)) = cv (y4 lam) (y4 lam) by
    unfold y4; simp only [cv_assoc]]
  rw [y4_sq, smul_smul]

lemma EY_y4 : cv (EY lam) (y4 lam) = y4 lam := by
  have h1 : rv (cv (EY lam) (y4 lam)) = rv (y4 lam) := by
    rw [rv_cv, rv_EY, y4_rv, rv_rv, ← EY_comm, EY_e4]
  have := congrArg rv h1
  rwa [rv_rv, rv_rv] at this

end Tab4

section Vec4

lemma P_mulVec' {d : ℕ} (n : ℕ) (π : Equiv.Perm (Fin n)) (v : (Fin n → Fin d) → ℂ)
    (y : Fin n → Fin d) : (tensorPermutation d n π *ᵥ v) y = v (y ∘ π) := by
  simp only [Matrix.mulVec, dotProduct, tensorPermutation, Matrix.of_apply]
  rw [Finset.sum_eq_single (y ∘ π)]
  · rw [if_pos]
    · ring
    · funext i; simp
  · intro x _ hx
    rw [if_neg]
    · ring
    · intro h
      apply hx
      rw [h]
      funext i; simp
  · simp

lemma Tm_mulVec {n : ℕ} (d : ℕ) (c : Equiv.Perm (Fin n) → ℂ) (v : (Fin n → Fin d) → ℂ)
    (x : Fin n → Fin d) : (Tm d c *ᵥ v) x = ∑ π, c π * v (x ∘ π) := by
  unfold Tm
  rw [Matrix.sum_mulVec, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro π _
  rw [Matrix.smul_mulVec, Pi.smul_apply, P_mulVec', smul_eq_mul]

variable {d n : ℕ} (lam : Partition d n)

lemma rowOf_lt_d (p : Fin n) : rowOf lam.val p.val < d := by
  have h1 := rowOf_lt lam.val (by rw [card_eq' lam]; exact p.isLt)
  have h2 : lam.val.colLen (colOf lam.val p.val) ≤ lam.val.colLen 0 :=
    lam.val.colLen_anti _ _ (Nat.zero_le _)
  have h3 := lam.property.2
  omega

/-- the row filling `w(p) = row(p)` of the column layout -/
def w4 : Fin n → Fin d := fun p => ⟨rowOf lam.val p.val, rowOf_lt_d lam p⟩

/-- the basis vector `|w⟩` -/
def ew : (Fin n → Fin d) → ℂ := fun x => if x = w4 lam then 1 else 0

lemma rowStab_inv {π : Equiv.Perm (Fin n)} (h : π ∈ rowStab n lam.val) :
    π⁻¹ ∈ rowStab n lam.val := by
  simp only [rowStab, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  intro p
  have := h (π⁻¹ p)
  rw [pinv_l] at this
  exact this.symm

lemma colStab_inv {π : Equiv.Perm (Fin n)} (h : π ∈ colStab n lam.val) :
    π⁻¹ ∈ colStab n lam.val := by
  simp only [colStab, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  intro p
  have := h (π⁻¹ p)
  rw [pinv_l] at this
  exact this.symm

lemma w4_comp {π : Equiv.Perm (Fin n)} (h : π ∈ rowStab n lam.val) : w4 lam ∘ π = w4 lam := by
  funext p
  simp only [rowStab, Finset.mem_filter, Finset.mem_univ, true_and] at h
  apply Fin.ext
  simp only [Function.comp_apply, w4]
  exact h p

lemma Tm_a4_ew : Tm d (a4 lam) *ᵥ ew lam = ((rowStab n lam.val).card : ℂ) • ew lam := by
  funext x
  rw [Tm_mulVec, Pi.smul_apply, smul_eq_mul]
  have e : ∀ π : Equiv.Perm (Fin n), a4 lam π * ew lam (x ∘ π) =
      (if π ∈ rowStab n lam.val then 1 else 0) * ew lam x := by
    intro π
    unfold a4 ew
    by_cases h : π ∈ rowStab n lam.val
    · rw [if_pos h]
      have hiff : x ∘ π = w4 lam ↔ x = w4 lam := by
        constructor
        · intro h'
          have : x = (x ∘ π) ∘ ⇑(π⁻¹) := by funext p; simp [pinv_l]
          rw [this, h', w4_comp lam (rowStab_inv lam h)]
        · intro h'; rw [h', w4_comp lam h]
      by_cases hx : x = w4 lam
      · rw [if_pos (hiff.mpr hx), if_pos hx]
      · rw [if_neg (fun h' => hx (hiff.mp h')), if_neg hx]
    · rw [if_neg h, zero_mul, zero_mul]
  simp_rw [e]
  rw [← Finset.sum_mul, Finset.sum_boole]
  simp

/-- the normalization of `|ϕ_λ⟩` -/
def c0 : ℂ := ((∏ c ∈ Finset.range (lam.val.rowLen 0),
  Real.sqrt ((lam.val.colLen c).factorial : ℝ) : ℝ) : ℂ)⁻¹

lemma c0_ne : c0 lam ≠ 0 := by
  unfold c0
  apply inv_ne_zero
  rw [Complex.ofReal_ne_zero]
  apply Finset.prod_ne_zero_iff.mpr
  intro c _
  apply Real.sqrt_ne_zero'.mpr
  exact_mod_cast Nat.factorial_pos _

lemma repState_eq : repState n d lam.val = c0 lam • (Tm d (b4 lam) *ᵥ ew lam) := by
  funext x
  unfold repState
  rw [Pi.smul_apply, smul_eq_mul, Tm_mulVec]
  congr 1
  have hR : (∑ π, b4 lam π * ew lam (x ∘ π)) =
      ∑ π ∈ colStab n lam.val, sg π * ew lam (x ∘ π) := by
    unfold b4
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hR]
  apply Finset.sum_nbij' (fun σ => σ⁻¹) (fun σ => σ⁻¹)
  · intro σ hσ; exact colStab_inv lam hσ
  · intro σ hσ; exact colStab_inv lam hσ
  · intro σ _; simp
  · intro σ _; simp
  · intro σ _
    have hiff : (∀ p, ((x p : ℕ) = rowOf lam.val (σ p).val)) ↔ x ∘ ⇑(σ⁻¹) = w4 lam := by
      constructor
      · intro h
        funext p
        apply Fin.ext
        simp only [Function.comp_apply, w4]
        have := h (σ⁻¹ p)
        rw [pinv_l] at this
        exact this
      · intro h p
        have := congrArg (fun f => (f (σ p) : ℕ)) h
        simp only [Function.comp_apply, pinv_r, w4] at this
        exact this
    unfold ew
    rw [sg_inv]
    by_cases h : ∀ p, ((x p : ℕ) = rowOf lam.val (σ p).val)
    · rw [if_pos h, if_pos (hiff.mp h), mul_one]; rfl
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h')), mul_zero]

/-- the Young symmetrizer `y = b a` acting on tensors -/
def Y4 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ := Tm d (y4 lam)

lemma Y4_ew : Y4 lam *ᵥ ew lam = ((rowStab n lam.val).card : ℂ) • (Tm d (b4 lam) *ᵥ ew lam) := by
  unfold Y4 y4
  rw [Tm_cv, ← Matrix.mulVec_mulVec, Tm_a4_ew, Matrix.mulVec_smul]

lemma rowStab_card_ne : ((rowStab n lam.val).card : ℂ) ≠ 0 := by
  have : (1 : Equiv.Perm (Fin n)) ∈ rowStab n lam.val := by simp [rowStab]
  have h := Finset.card_pos.mpr ⟨1, this⟩
  exact_mod_cast h.ne'

/-- `|ϕ_λ⟩ = (c₀/|R|) Y |w⟩` -/
lemma phi_Y : repState n d lam.val =
    (c0 lam / ((rowStab n lam.val).card : ℂ)) • (Y4 lam *ᵥ ew lam) := by
  rw [Y4_ew, smul_smul, div_mul_cancel₀ _ (rowStab_card_ne lam), ← repState_eq]

lemma iso_Y4 : isotypicProjector lam * Y4 lam = Y4 lam := by
  unfold Y4
  rw [iso_eq, ← Tm_cv, EY_y4]

lemma iso_phi : isotypicProjector lam *ᵥ repState n d lam.val = repState n d lam.val := by
  rw [phi_Y, Matrix.mulVec_smul, Matrix.mulVec_mulVec, iso_Y4]

lemma phi_w4 : repState n d lam.val (w4 lam) = c0 lam := by
  unfold repState
  rw [show ((∏ c ∈ Finset.range (lam.val.rowLen 0),
      Real.sqrt ((lam.val.colLen c).factorial : ℝ) : ℝ) : ℂ)⁻¹ = c0 lam from rfl]
  rw [Finset.sum_eq_single 1]
  · have : ∀ p, ((w4 lam p : ℕ) = rowOf lam.val ((1 : Equiv.Perm (Fin n)) p).val) := by
      intro p; rfl
    rw [if_pos this]
    simp
  · intro σ hσ h1
    rw [if_neg]
    intro h
    apply h1
    ext p
    simp only [colStab, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hr := h p
    simp only [w4] at hr
    have := lay_inj lam.val (by rw [card_eq' lam]; exact (σ p).isLt)
      (by rw [card_eq' lam]; exact p.isLt) hr.symm (hσ p)
    simpa using this
  · intro h
    exact absurd (by simp [colStab]) h

lemma phi_ne : repState n d lam.val ≠ 0 := by
  intro h
  have := congrFun h (w4 lam)
  rw [phi_w4] at this
  exact c0_ne lam this

end Vec4

section Lay6

variable {k d : ℕ} (hk : 1 ≤ k) (lam : Partition d (k + 1))
  (hlam : lam.val.rowLens = 2 :: List.replicate (k - 1) 1)

include hk hlam

lemma co1 : colOffset lam.val 1 = k := by
  rw [colOffset_succ, colOffset_zero, shape_colLen0 hk lam hlam]; simp

lemma co2 : colOffset lam.val 2 = k + 1 := by
  rw [colOffset_succ, co1 hk lam hlam, shape_colLen1 hk lam hlam]

lemma rl0 : lam.val.rowLen 0 = 2 := by
  rw [shape_rowLen_lt hk lam hlam 0 (by omega)]; simp

lemma colOf_lt {p : ℕ} (hp : p < k) : colOf lam.val p = 0 := by
  unfold colOf
  rw [rl0 hk lam hlam, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c hc
  have hc' : c < 2 := Finset.mem_range.mp hc
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
  · rw [co1 hk lam hlam]; omega
  · rw [co2 hk lam hlam]; omega

lemma colOf_k : colOf lam.val k = 1 := by
  unfold colOf
  rw [rl0 hk lam hlam]
  have : (Finset.range 2).filter (fun c => colOffset lam.val (c + 1) ≤ k) = {0} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
      · rfl
      · rw [co2 hk lam hlam] at h2; omega
    · rintro rfl
      exact ⟨by omega, by rw [co1 hk lam hlam]⟩
  rw [this, Finset.card_singleton]

lemma rowOf_lt' {p : ℕ} (hp : p < k) : rowOf lam.val p = p := by
  unfold rowOf; rw [colOf_lt hk lam hlam hp, colOffset_zero]; simp

lemma rowOf_k : rowOf lam.val k = 0 := by
  unfold rowOf; rw [colOf_k hk lam hlam, co1 hk lam hlam]; simp

lemma colStab_iff (σ : Equiv.Perm (Fin (k + 1))) :
    σ ∈ colStab (k + 1) lam.val ↔ σ (Fin.last k) = Fin.last k := by
  simp only [colStab, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcol : ∀ p : Fin (k + 1), colOf lam.val p.val = if p = Fin.last k then 1 else 0 := by
    intro p
    by_cases hp : p = Fin.last k
    · rw [if_pos hp, hp, Fin.val_last, colOf_k hk lam hlam]
    · rw [if_neg hp]
      apply colOf_lt hk lam hlam
      have := p.isLt
      have : p.val ≠ k := fun h => hp (Fin.ext (by simpa using h))
      omega
  simp only [hcol]
  constructor
  · intro h
    have := h (Fin.last k)
    simp only [if_true] at this
    by_contra hne
    rw [if_neg hne] at this
    exact absurd this (by norm_num)
  · intro h p
    by_cases hp : p = Fin.last k
    · rw [hp, h]
    · have : σ p ≠ Fin.last k := by
        intro h'
        apply hp
        apply σ.injective
        rw [h', h]
      rw [if_neg this, if_neg hp]

end Lay6

section Fix6

lemma sum_fix_last (k : ℕ) :
    (∑ w : Equiv.Perm (Fin (k + 1)), if w (Fin.last k) = Fin.last k then (1 : ℂ) else 0) =
      (k.factorial : ℂ) := by
  rw [← sum_fix0 k]
  rw [← Equiv.sum_comp (MulAut.conj (Equiv.swap (0 : Fin (k + 1)) (Fin.last k))).toEquiv]
  apply Finset.sum_congr rfl
  intro w _
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply,
    Equiv.Perm.mul_apply, Equiv.swap_inv, Equiv.swap_apply_right]
  have : (Equiv.swap (0 : Fin (k + 1)) (Fin.last k)) (w 0) = Fin.last k ↔ w 0 = 0 := by
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  by_cases h : w 0 = 0
  · rw [if_pos (this.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (this.mp h')), if_neg h]

end Fix6

section Anti6

variable {k : ℕ}

/-- the signed indicator of the permutations fixing the last qudit -/
def gL (k : ℕ) : Equiv.Perm (Fin (k + 1)) → ℂ :=
  fun z => if z (Fin.last k) = Fin.last k then sg z else 0

/-- the antisymmetrizer of the first `k` qudits in the group algebra -/
def aL (k : ℕ) : Equiv.Perm (Fin (k + 1)) → ℂ := ((k.factorial : ℂ))⁻¹ • gL k

/-- the full antisymmetrizer in the group algebra -/
def aF (k : ℕ) : Equiv.Perm (Fin (k + 1)) → ℂ := (((k + 1).factorial : ℂ))⁻¹ • fun z => sg z

lemma firstK_card (k : ℕ) : (firstK (k + 1) k).card = k := by
  have : firstK (k + 1) k = Finset.univ.erase (Fin.last k) := by
    ext i
    simp only [firstK, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      and_true]
    constructor
    · intro h h'; rw [h'] at h; simp at h
    · intro h
      have := i.isLt
      have : i.val ≠ k := fun h' => h (Fin.ext (by simpa using h'))
      omega
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  simp

lemma Tm_aL (d : ℕ) : Tm d (aL k) = antisymOn d (firstK (k + 1) k) := by
  unfold antisymOn aL
  rw [firstK_card, Tm_smul']
  congr 1
  unfold Tm gL
  have hiff : ∀ π : Equiv.Perm (Fin (k + 1)),
      (∀ i, i ∉ firstK (k + 1) k → π i = i) ↔ π (Fin.last k) = Fin.last k := by
    intro π
    constructor
    · intro h; apply h; simp [firstK]
    · intro h i hi
      have : i = Fin.last k := by
        simp only [firstK, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        exact Fin.ext (by have := i.isLt; simp; omega)
      rw [this, h]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro π _
  by_cases h : π (Fin.last k) = Fin.last k
  · rw [if_pos h, if_pos ((hiff π).mpr h)]; rfl
  · rw [if_neg h, if_neg (fun h' => h ((hiff π).mp h')), zero_smul]

lemma Tm_aF (d : ℕ) : Tm d (aF k) = antisymOn d (Finset.univ : Finset (Fin (k + 1))) := by
  unfold antisymOn aF
  rw [Finset.card_univ, Fintype.card_fin, Tm_smul']
  congr 1
  unfold Tm
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro π _
  rw [if_pos (fun i hi => absurd (Finset.mem_univ i) hi)]
  rfl

lemma cv_dl_gL {σ : Equiv.Perm (Fin (k + 1))} (hσ : σ (Fin.last k) = Fin.last k) :
    cv (dl σ) (gL k) = sg σ • gL k := by
  rw [cv_dl_left]
  funext z
  simp only [gL, Pi.smul_apply, smul_eq_mul]
  have hiff : (σ⁻¹ * z) (Fin.last k) = Fin.last k ↔ z (Fin.last k) = Fin.last k := by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, hσ]
  by_cases h : z (Fin.last k) = Fin.last k
  · rw [if_pos (hiff.mpr h), if_pos h, sg_mul, sg_inv]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, mul_zero]

lemma cv_gL_dl {σ : Equiv.Perm (Fin (k + 1))} (hσ : σ (Fin.last k) = Fin.last k) :
    cv (gL k) (dl σ) = sg σ • gL k := by
  rw [cv_dl_right]
  funext z
  simp only [gL, Pi.smul_apply, smul_eq_mul]
  have hσ' : σ⁻¹ (Fin.last k) = Fin.last k := by rw [Equiv.Perm.inv_eq_iff_eq, hσ]
  have hiff : (z * σ⁻¹) (Fin.last k) = Fin.last k ↔ z (Fin.last k) = Fin.last k := by
    rw [Equiv.Perm.mul_apply, hσ']
  by_cases h : z (Fin.last k) = Fin.last k
  · rw [if_pos (hiff.mpr h), if_pos h, sg_mul, sg_inv]; ring
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, mul_zero]

lemma gL_sq : cv (gL k) (gL k) = ((k.factorial : ℂ)) • gL k := by
  have hd := decomp (gL k)
  rw [show cv (gL k) (gL k) = cv (∑ g, gL k g • dl g) (gL k) by rw [← hd]]
  rw [cv_sum_left]
  have e : ∀ g : Equiv.Perm (Fin (k + 1)), cv (gL k g • dl g) (gL k) =
      (if g (Fin.last k) = Fin.last k then (1 : ℂ) else 0) • gL k := by
    intro g
    rw [cv_smul_left]
    by_cases h : g (Fin.last k) = Fin.last k
    · have h1 : gL k g = sg g := if_pos h
      rw [cv_dl_gL h, smul_smul, if_pos h, h1, show sg g * sg g = 1 from sgc_mul_self g]
    · have h0 : gL k g = 0 := if_neg h
      rw [h0, zero_smul, if_neg h, zero_smul]
  simp_rw [e]
  rw [← Finset.sum_smul, sum_fix_last]

lemma aL_sq : cv (aL k) (aL k) = aL k := by
  unfold aL
  rw [cv_smul_left, cv_smul_right, gL_sq, smul_smul, smul_smul]
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  congr 1
  field_simp

lemma cv_aL_dl {σ : Equiv.Perm (Fin (k + 1))} (hσ : σ (Fin.last k) = Fin.last k) :
    cv (aL k) (dl σ) = sg σ • aL k := by
  unfold aL
  rw [cv_smul_left, cv_gL_dl hσ, smul_comm]

lemma cv_dl_aL {σ : Equiv.Perm (Fin (k + 1))} (hσ : σ (Fin.last k) = Fin.last k) :
    cv (dl σ) (aL k) = sg σ • aL k := by
  unfold aL
  rw [cv_smul_right, cv_dl_gL hσ, smul_comm]

lemma cv_dl_aF (g : Equiv.Perm (Fin (k + 1))) : cv (dl g) (aF k) = sg g • aF k := by
  rw [cv_dl_left]
  funext z
  simp only [aF, Pi.smul_apply, smul_eq_mul, sg_mul, sg_inv]
  ring

/-- the coset decomposition `A_{k+1} = (1/(k+1)) (1 - Σ_{j ≠ last} (j last)) A_k` -/
lemma aF_coset : aF k = ((k : ℂ) + 1)⁻¹ • cv (dl 1 - ∑ j : Fin (k + 1),
    (if j = Fin.last k then 0 else dl (Equiv.swap j (Fin.last k)))) (aL k) := by
  funext z
  rw [cv_sub_left, cv_sum_left, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, cv_dl_left]
  have e : ∀ j : Fin (k + 1), cv (if j = Fin.last k then 0 else dl (Equiv.swap j (Fin.last k)))
      (aL k) z = if z (Fin.last k) = j ∧ j ≠ Fin.last k then
        -(((k.factorial : ℂ))⁻¹ * sg z) else 0 := by
    intro j
    by_cases hj : j = Fin.last k
    · rw [if_pos hj, cv_zero_left, if_neg (fun h => h.2 hj)]; rfl
    · rw [if_neg hj, cv_dl_left]
      simp only [aL, gL, Pi.smul_apply, smul_eq_mul, Equiv.swap_inv]
      have hiff : (Equiv.swap j (Fin.last k) * z) (Fin.last k) = Fin.last k ↔
          z (Fin.last k) = j := by
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
      by_cases h : z (Fin.last k) = j
      · rw [if_pos (hiff.mpr h), if_pos ⟨h, hj⟩, sg_mul]
        simp [sg, Equiv.Perm.sign_swap hj]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg (fun h' => h h'.1), mul_zero]
  simp_rw [e]
  simp only [aF, aL, gL, Pi.smul_apply, smul_eq_mul, inv_one, one_mul]
  have hsum : (∑ j : Fin (k + 1), if z (Fin.last k) = j ∧ j ≠ Fin.last k then
      -(((k.factorial : ℂ))⁻¹ * sg z) else 0) =
      if z (Fin.last k) = Fin.last k then 0 else -(((k.factorial : ℂ))⁻¹ * sg z) := by
    rw [Finset.sum_eq_single (z (Fin.last k))]
    · by_cases h : z (Fin.last k) = Fin.last k
      · rw [if_neg (fun h' => h'.2 h), if_pos h]
      · rw [if_pos ⟨rfl, h⟩, if_neg h]
    · intro j _ hj
      rw [if_neg (fun h' => hj h'.1.symm)]
    · simp
  rw [hsum]
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (show k + 1 ≠ 0 by omega)
  have hf : (((k + 1).factorial : ℕ) : ℂ) = ((k : ℂ) + 1) * (k.factorial : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hkf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [hf]
  by_cases h : z (Fin.last k) = Fin.last k
  · rw [if_pos h, if_pos h]
    field_simp
    ring
  · rw [if_neg h, if_neg h]
    field_simp
    ring

end Anti6

section Vec6

variable {k d : ℕ} (hk : 1 ≤ k) (lam : Partition d (k + 1))
  (hlam : lam.val.rowLens = 2 :: List.replicate (k - 1) 1)

include hk hlam in
lemma aY_eq6 : aY lam = dl 1 + dl (Equiv.swap (px0 hk lam hlam) (py hk lam hlam)) := by
  funext z
  simp only [aY, Pi.add_apply, dl]
  have hne : (1 : Equiv.Perm (Fin (k + 1))) ≠ Equiv.swap (px0 hk lam hlam) (py hk lam hlam) := by
    intro h
    have := congrArg (fun p : Equiv.Perm (Fin (k + 1)) => p (px0 hk lam hlam)) h
    simp only [Equiv.Perm.one_apply, Equiv.swap_apply_left] at this
    exact px0_ne_py hk lam hlam this
  by_cases h1 : z = 1
  · rw [if_pos ((mem_R_iff hk lam hlam z).mpr (Or.inl h1)), if_pos h1,
      if_neg (by rw [h1]; exact hne)]
    ring
  · by_cases h2 : z = Equiv.swap (px0 hk lam hlam) (py hk lam hlam)
    · rw [if_pos ((mem_R_iff hk lam hlam z).mpr (Or.inr h2)), if_neg h1, if_pos h2]
      ring
    · rw [if_neg (fun h => ((mem_R_iff hk lam hlam z).mp h).elim h1 h2), if_neg h1, if_neg h2]
      ring

include hk hlam in
lemma cv_aY_aF : cv (aY lam) (aF k) = 0 := by
  rw [aY_eq6 hk lam hlam, cv_add_left, cv_dl_aF, cv_dl_aF]
  have h1 : sg (1 : Equiv.Perm (Fin (k + 1))) = 1 := by simp [sg]
  have h2 : sg (Equiv.swap (px0 hk lam hlam) (py hk lam hlam)) = -1 := by
    simp [sg, Equiv.Perm.sign_swap (px0_ne_py hk lam hlam)]
  rw [h1, h2, one_smul, neg_one_smul, add_neg_cancel]

lemma cv_bY_aF : ∃ c : ℂ, cv (bY lam) (aF k) = c • aF k := by
  refine ⟨∑ q, bY lam q * sg q, ?_⟩
  have hd := decomp (bY lam)
  rw [show cv (bY lam) (aF k) = cv (∑ q, bY lam q • dl q) (aF k) by rw [← hd], cv_sum_left,
    Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro q _
  rw [cv_smul_left, cv_dl_aF, smul_smul]

include hk hlam in
lemma cv_fY_aF : cv (fY lam) (aF k) = 0 := by
  obtain ⟨c, hc⟩ := cv_bY_aF lam
  unfold fY eY
  rw [cv_smul_left, cv_assoc, hc, cv_smul_right, cv_aY_aF hk lam hlam, smul_zero, smul_zero]

lemma cj_aF (h : Equiv.Perm (Fin (k + 1))) : cj h (aF k) = aF k := by
  funext z
  simp only [cj, aF, Pi.smul_apply, smul_eq_mul]
  rw [sg_mul, sg_mul, sg_inv]
  have h2 : sg h * sg h = 1 := sgc_mul_self h
  linear_combination ((((k + 1).factorial : ℂ))⁻¹ * sg z) * h2

include hk hlam in
lemma EY_aF : cv (EY lam) (aF k) = 0 := by
  have hEsum : EY lam = fY lam 1 • ∑ h : Equiv.Perm (Fin (k + 1)), cj h (fY lam) := by
    funext z
    simp only [EY, cj, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [hEsum, cv_smul_left, cv_sum_left]
  have : ∀ h : Equiv.Perm (Fin (k + 1)), cv (cj h (fY lam)) (aF k) = 0 := by
    intro h
    rw [← cj_aF h, ← cj_cv, cv_fY_aF hk lam hlam]
    funext z; rfl
  simp_rw [this]
  simp

include hk hlam in
lemma AF_iso : antisymOn d (Finset.univ : Finset (Fin (k + 1))) * isotypicProjector lam = 0 := by
  rw [iso_eq, ← Tm_aF, ← Tm_cv, ← EY_comm, EY_aF hk lam hlam, Tm_zero']

lemma Tm_sub' {n : ℕ} (d : ℕ) (x y : Equiv.Perm (Fin n) → ℂ) :
    Tm d (x - y) = Tm d x - Tm d y := by
  unfold Tm
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro π _
  simp [sub_smul]

lemma AF_coset_op : antisymOn d (Finset.univ : Finset (Fin (k + 1))) =
    ((k : ℂ) + 1)⁻¹ • ((1 - ∑ j : Fin (k + 1), (if j = Fin.last k then 0 else
      tensorPermutation d (k + 1) (Equiv.swap j (Fin.last k)))) *
        antisymOn d (firstK (k + 1) k)) := by
  rw [← Tm_aF, aF_coset, Tm_smul', Tm_cv, Tm_sub', Tm_sum', Tm_dl, T_one', Tm_aL]
  congr 3
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = Fin.last k
  · rw [if_pos h, if_pos h, Tm_zero']
  · rw [if_neg h, if_neg h, Tm_dl]

lemma A_P {σ : Equiv.Perm (Fin (k + 1))} (hσ : σ (Fin.last k) = Fin.last k) :
    antisymOn d (firstK (k + 1) k) * tensorPermutation d (k + 1) σ =
      sg σ • antisymOn d (firstK (k + 1) k) := by
  rw [← Tm_aL, ← Tm_dl d σ, ← Tm_cv, cv_aL_dl hσ, Tm_smul']

lemma P_A {σ : Equiv.Perm (Fin (k + 1))} (hσ : σ (Fin.last k) = Fin.last k) :
    tensorPermutation d (k + 1) σ * antisymOn d (firstK (k + 1) k) =
      sg σ • antisymOn d (firstK (k + 1) k) := by
  rw [← Tm_aL, ← Tm_dl d σ, ← Tm_cv, cv_dl_aL hσ, Tm_smul']

include hk hlam in
/-- a vector of `range Π_λ ∩ range Π⁻_{S₀}` lies in the range of `Π⁻_{S₀} Π⁺_{0,k}` -/
lemma key_vec (v : (Fin (k + 1) → Fin d) → ℂ) (hP : isotypicProjector lam *ᵥ v = v)
    (hA : antisymOn d (firstK (k + 1) k) *ᵥ v = v) :
    v = ((2 * (k : ℂ)) / ((k : ℂ) + 1)) • (antisymOn d (firstK (k + 1) k) *ᵥ
      (symPair d (0 : Fin (k + 1)) (Fin.last k) *ᵥ v)) := by
  set A := antisymOn d (firstK (k + 1) k) with hAdef
  have hl0 : (0 : Fin (k + 1)) ≠ Fin.last k := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have h0 : antisymOn d (Finset.univ : Finset (Fin (k + 1))) *ᵥ v = 0 := by
    rw [← hP, Matrix.mulVec_mulVec, AF_iso hk lam hlam, Matrix.zero_mulVec]
  have h1 : (∑ j : Fin (k + 1), (if j = Fin.last k then 0 else
      tensorPermutation d (k + 1) (Equiv.swap j (Fin.last k)) *ᵥ v)) = v := by
    rw [AF_coset_op, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← hAdef, hA, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.sum_mulVec] at h0
    have hk1 : ((k : ℂ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (show k + 1 ≠ 0 by omega))
    rcases smul_eq_zero.mp h0 with h | h
    · exact absurd h hk1
    · have hs := (sub_eq_zero.mp h).symm
      refine Eq.trans ?_ hs
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = Fin.last k
      · simp [hj]
      · simp only [hj, if_false]
  have hPv : ∀ j : Fin (k + 1), j ≠ Fin.last k → j ≠ 0 →
      tensorPermutation d (k + 1) (Equiv.swap 0 j) *ᵥ v = -v := by
    intro j hj hj0
    have hσ : Equiv.swap 0 j (Fin.last k) = Fin.last k :=
      Equiv.swap_apply_of_ne_of_ne hl0.symm (Ne.symm hj)
    conv_lhs => rw [← hA]
    rw [Matrix.mulVec_mulVec, P_A hσ, Matrix.smul_mulVec, hA]
    simp [sg, Equiv.Perm.sign_swap (Ne.symm hj0)]
  have h2 : ∀ j : Fin (k + 1), j ≠ Fin.last k →
      A *ᵥ (tensorPermutation d (k + 1) (Equiv.swap j (Fin.last k)) *ᵥ v) =
        A *ᵥ (tensorPermutation d (k + 1) (Equiv.swap 0 (Fin.last k)) *ᵥ v) := by
    intro j hj
    by_cases hj0 : j = 0
    · rw [hj0]
    · have hσ : Equiv.swap 0 j (Fin.last k) = Fin.last k :=
        Equiv.swap_apply_of_ne_of_ne hl0.symm (Ne.symm hj)
      have hconj : Equiv.swap j (Fin.last k) =
          Equiv.swap 0 j * Equiv.swap 0 (Fin.last k) * Equiv.swap 0 j := by
        have := Equiv.swap_apply_apply (Equiv.swap 0 j) 0 (Fin.last k)
        rw [Equiv.swap_apply_left, hσ, Equiv.swap_inv] at this
        exact this
      have hsg : sg (Equiv.swap (0 : Fin (k + 1)) j) = -1 := by
        simp [sg, Equiv.Perm.sign_swap (Ne.symm hj0)]
      calc A *ᵥ (tensorPermutation d (k + 1) (Equiv.swap j (Fin.last k)) *ᵥ v)
          = A *ᵥ (tensorPermutation d (k + 1) (Equiv.swap 0 j) *ᵥ
              (tensorPermutation d (k + 1) (Equiv.swap 0 (Fin.last k)) *ᵥ
                (tensorPermutation d (k + 1) (Equiv.swap 0 j) *ᵥ v))) := by
            rw [hconj]
            simp only [← T_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = -((A * tensorPermutation d (k + 1) (Equiv.swap 0 j)) *ᵥ
              (tensorPermutation d (k + 1) (Equiv.swap 0 (Fin.last k)) *ᵥ v)) := by
            simp only [hPv j hj hj0, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = A *ᵥ (tensorPermutation d (k + 1) (Equiv.swap 0 (Fin.last k)) *ᵥ v) := by
            rw [hAdef, A_P hσ, hsg, Matrix.smul_mulVec, neg_one_smul, neg_neg]
  have h3 : (k : ℂ) • (A *ᵥ (tensorPermutation d (k + 1) (Equiv.swap 0 (Fin.last k)) *ᵥ v)) = v := by
    have := congrArg (fun w => A *ᵥ w) h1
    try simp only at this
    rw [hA, Matrix.mulVec_sum] at this
    refine Eq.trans ?_ this
    have e : ∀ j : Fin (k + 1), A *ᵥ (if j = Fin.last k then 0 else
        tensorPermutation d (k + 1) (Equiv.swap j (Fin.last k)) *ᵥ v) =
        if j = Fin.last k then 0 else
          A *ᵥ (tensorPermutation d (k + 1) (Equiv.swap 0 (Fin.last k)) *ᵥ v) := by
      intro j
      by_cases hj : j = Fin.last k
      · rw [if_pos hj, if_pos hj, Matrix.mulVec_zero]
      · rw [if_neg hj, if_neg hj, h2 j hj]
    simp_rw [e]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.castSucc_ne_last, if_false, if_true, add_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    rw [Nat.cast_smul_eq_nsmul]
  rw [symPair_eq, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul,
    Matrix.mulVec_add, hA]
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (show k + 1 ≠ 0 by omega)
  have h4 : A *ᵥ (tensorPermutation d (k + 1) (Equiv.swap 0 (Fin.last k)) *ᵥ v) =
      ((k : ℂ))⁻¹ • v := by
    have := congrArg (fun w => ((k : ℂ))⁻¹ • w) h3
    simp only [smul_smul, inv_mul_cancel₀ hk0, one_smul] at this
    exact this
  rw [h4, smul_add, smul_smul, ← add_smul, smul_smul]
  conv_lhs => rw [← one_smul ℂ v]
  congr 1
  field_simp
  try ring

include hk hlam in
/-- `Π⁻_{S₀} P_{(j k)} v = v / k` on `range Π_λ ∩ range Π⁻_{S₀}` -/
lemma A_swap_v (v : (Fin (k + 1) → Fin d) → ℂ) (hP : isotypicProjector lam *ᵥ v = v)
    (hA : antisymOn d (firstK (k + 1) k) *ᵥ v = v) :
    ∀ j : Fin (k + 1), j ≠ Fin.last k → antisymOn d (firstK (k + 1) k) *ᵥ
      (tensorPermutation d (k + 1) (Equiv.swap j (Fin.last k)) *ᵥ v) = ((k : ℂ))⁻¹ • v := by
  set A := antisymOn d (firstK (k + 1) k) with hAdef
  have hl0 : (0 : Fin (k + 1)) ≠ Fin.last k := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have h0 : antisymOn d (Finset.univ : Finset (Fin (k + 1))) *ᵥ v = 0 := by
    rw [← hP, Matrix.mulVec_mulVec, AF_iso hk lam hlam, Matrix.zero_mulVec]
  have h1 : (∑ j : Fin (k + 1), (if j = Fin.last k then 0 else
      tensorPermutation d (k + 1) (Equiv.swap j (Fin.last k)) *ᵥ v)) = v := by
    rw [AF_coset_op, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← hAdef, hA, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.sum_mulVec] at h0
    have hk1 : ((k : ℂ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (show k + 1 ≠ 0 by omega))
    rcases smul_eq_zero.mp h0 with h | h
    · exact absurd h hk1
    · have hs := (sub_eq_zero.mp h).symm
      refine Eq.trans ?_ hs
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = Fin.last k
      · simp [hj]
      · simp only [hj, if_false]
  have hPv : ∀ j : Fin (k + 1), j ≠ Fin.last k → j ≠ 0 →
      tensorPermutation d (k + 1) (Equiv.swap 0 j) *ᵥ v = -v := by
    intro j hj hj0
    have hσ : Equiv.swap 0 j (Fin.last k) = Fin.last k :=
      Equiv.swap_apply_of_ne_of_ne hl0.symm (Ne.symm hj)
    conv_lhs => rw [← hA]
    rw [Matrix.mulVec_mulVec, P_A hσ, Matrix.smul_mulVec, hA]
    simp [sg, Equiv.Perm.sign_swap (Ne.symm hj0)]
  have h2 : ∀ j : Fin (k + 1), j ≠ Fin.last k →
      A *ᵥ (tensorPermutation d (k + 1) (Equiv.swap j (Fin.last k)) *ᵥ v) =
        A *ᵥ (tensorPermutation d (k + 1) (Equiv.swap 0 (Fin.last k)) *ᵥ v) := by
    intro j hj
    by_cases hj0 : j = 0
    · rw [hj0]
    · have hσ : Equiv.swap 0 j (Fin.last k) = Fin.last k :=
        Equiv.swap_apply_of_ne_of_ne hl0.symm (Ne.symm hj)
      have hconj : Equiv.swap j (Fin.last k) =
          Equiv.swap 0 j * Equiv.swap 0 (Fin.last k) * Equiv.swap 0 j := by
        have := Equiv.swap_apply_apply (Equiv.swap 0 j) 0 (Fin.last k)
        rw [Equiv.swap_apply_left, hσ, Equiv.swap_inv] at this
        exact this
      have hsg : sg (Equiv.swap (0 : Fin (k + 1)) j) = -1 := by
        simp [sg, Equiv.Perm.sign_swap (Ne.symm hj0)]
      calc A *ᵥ (tensorPermutation d (k + 1) (Equiv.swap j (Fin.last k)) *ᵥ v)
          = A *ᵥ (tensorPermutation d (k + 1) (Equiv.swap 0 j) *ᵥ
              (tensorPermutation d (k + 1) (Equiv.swap 0 (Fin.last k)) *ᵥ
                (tensorPermutation d (k + 1) (Equiv.swap 0 j) *ᵥ v))) := by
            rw [hconj]
            simp only [← T_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = -((A * tensorPermutation d (k + 1) (Equiv.swap 0 j)) *ᵥ
              (tensorPermutation d (k + 1) (Equiv.swap 0 (Fin.last k)) *ᵥ v)) := by
            simp only [hPv j hj hj0, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = A *ᵥ (tensorPermutation d (k + 1) (Equiv.swap 0 (Fin.last k)) *ᵥ v) := by
            rw [hAdef, A_P hσ, hsg, Matrix.smul_mulVec, neg_one_smul, neg_neg]
  have h3 : (k : ℂ) • (A *ᵥ (tensorPermutation d (k + 1) (Equiv.swap 0 (Fin.last k)) *ᵥ v)) = v := by
    have := congrArg (fun w => A *ᵥ w) h1
    try simp only at this
    rw [hA, Matrix.mulVec_sum] at this
    refine Eq.trans ?_ this
    have e : ∀ j : Fin (k + 1), A *ᵥ (if j = Fin.last k then 0 else
        tensorPermutation d (k + 1) (Equiv.swap j (Fin.last k)) *ᵥ v) =
        if j = Fin.last k then 0 else
          A *ᵥ (tensorPermutation d (k + 1) (Equiv.swap 0 (Fin.last k)) *ᵥ v) := by
      intro j
      by_cases hj : j = Fin.last k
      · rw [if_pos hj, if_pos hj, Matrix.mulVec_zero]
      · rw [if_neg hj, if_neg hj, h2 j hj]
    simp_rw [e]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.castSucc_ne_last, if_false, if_true, add_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    rw [Nat.cast_smul_eq_nsmul]
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have h4 : A *ᵥ (tensorPermutation d (k + 1) (Equiv.swap 0 (Fin.last k)) *ᵥ v) =
      ((k : ℂ))⁻¹ • v := by
    have := congrArg (fun w => ((k : ℂ))⁻¹ • w) h3
    simp only [smul_smul, inv_mul_cancel₀ hk0, one_smul] at this
    exact this
  intro j hj
  rw [h2 j hj, h4]

end Vec6

section TP6

variable {d : ℕ}

lemma tensorPow_smul {ι : Type} [Fintype ι] (c : ℂ) (M : Matrix (Fin d) (Fin d) ℂ) :
    tensorPow (ι := ι) (c • M) = (c ^ Fintype.card ι) • tensorPow (ι := ι) M := by
  ext y x
  simp only [tensorPow, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ]

lemma tensorPow_P {n : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (π : Equiv.Perm (Fin n)) :
    tensorPow (ι := Fin n) M * tensorPermutation d n π =
      tensorPermutation d n π * tensorPow (ι := Fin n) M := by
  ext y x
  simp only [Matrix.mul_apply, tensorPow, tensorPermutation, Matrix.of_apply]
  rw [Finset.sum_eq_single (x ∘ π.symm), Finset.sum_eq_single (y ∘ π)]
  · rw [if_pos rfl, if_pos (by funext i; simp), mul_one, one_mul]
    rw [← Equiv.prod_comp π]
    simp
  · intro b _ hb
    rw [if_neg (fun h => hb (by rw [h]; funext i; simp)), zero_mul]
  · simp
  · intro b _ hb
    rw [if_neg hb, mul_zero]
  · simp

lemma tensorPow_Tm {n : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (c : Equiv.Perm (Fin n) → ℂ) :
    tensorPow (ι := Fin n) M * Tm d c = Tm d c * tensorPow (ι := Fin n) M := by
  unfold Tm
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro π _
  rw [Matrix.mul_smul, Matrix.smul_mul, tensorPow_P]

lemma tensorPow_basis {n : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (x : Fin n → Fin d) :
    tensorPow (ι := Fin n) M *ᵥ (fun y => if y = x then (1 : ℂ) else 0) =
      fun y => ∏ i, M (y i) (x i) := by
  funext y
  simp only [Matrix.mulVec, dotProduct, tensorPow, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

lemma exists_unitary_cols (k : ℕ) (v : Fin d → EuclideanSpace ℂ (Fin d))
    (hv : Orthonormal ℂ ({j : Fin d | j.val < k}.domRestrict v)) :
    ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ, ∀ j : Fin d, j.val < k → ∀ i, U i j = v j i := by
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℂ)
    (E := EuclideanSpace ℂ (Fin d)) (by simp) hv
  refine ⟨(EuclideanSpace.basisFun (Fin d) ℂ).toBasis.toMatrix b,
    (EuclideanSpace.basisFun (Fin d) ℂ).toMatrix_orthonormalBasis_mem_unitary b, ?_⟩
  intro j hj i
  rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, hb j hj]

lemma su_of_unitary (hd : 0 < d) (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧ c • U ∈ Matrix.specialUnitaryGroup (Fin d) ℂ := by
  have hdet := Matrix.det_of_mem_unitary hU
  have hn1 : ‖U.det‖ = 1 := CStarRing.norm_of_mem_unitary hdet
  have hdet0 : U.det ≠ 0 := by
    intro h; rw [h, norm_zero] at hn1; exact zero_ne_one hn1
  set c : ℂ := (U.det)⁻¹ ^ ((d : ℂ)⁻¹) with hc
  have hcd : c ^ d = (U.det)⁻¹ := Complex.cpow_nat_inv_pow _ (by omega)
  have hcn : ‖c‖ = 1 := by
    have h1 : ‖c‖ ^ d = 1 := by
      rw [← norm_pow, hcd, norm_inv, hn1, inv_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) (by omega)).mp h1
  have hc0 : c ≠ 0 := by
    intro h; rw [h, norm_zero] at hcn; exact zero_ne_one hcn
  refine ⟨c, hc0, ?_⟩
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff']
    have hU' := (Matrix.mem_unitaryGroup_iff').mp hU
    have hcc : star c * c = 1 := by
      have := Complex.conj_mul' c
      rw [hcn] at this
      simpa using this
    rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, hU', smul_smul]
    first
      | (rw [hcc, one_smul])
      | (rw [show (c * star c : ℂ) = star c * c by ring, hcc, one_smul])
  · rw [Matrix.det_smul, Fintype.card_fin, hcd, inv_mul_cancel₀ hdet0]

end TP6

section Span6

variable {k d : ℕ} (hk : 1 ≤ k) (lam : Partition d (k + 1))
  (hlam : lam.val.rowLens = 2 :: List.replicate (k - 1) 1)

/-- the orbit span `span{U^{⊗(k+1)} |ϕ_λ⟩ : U ∈ SU(d)}` -/
def Xsp (lam : Partition d (k + 1)) : Submodule ℂ (Vec (k + 1) d) :=
  Submodule.span ℂ (Set.range fun U : Matrix.specialUnitaryGroup (Fin d) ℂ =>
    tensorPow (ι := Fin (k + 1)) (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ repState (k + 1) d lam.val)

include hk hlam in
lemma hkd6 : k ≤ d := by
  have h1 := lam.property.2
  rw [shape_colLen0 hk lam hlam] at h1
  exact h1

include hk hlam in
lemma mem_X_unitary (U : Matrix (Fin d) (Fin d) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    tensorPow (ι := Fin (k + 1)) U *ᵥ repState (k + 1) d lam.val ∈ Xsp lam := by
  have hd : 0 < d := by have := hkd6 hk lam hlam; omega
  obtain ⟨c, hc0, hcU⟩ := su_of_unitary hd U hU
  have hmem : tensorPow (ι := Fin (k + 1)) (c • U) *ᵥ repState (k + 1) d lam.val ∈ Xsp lam :=
    Submodule.subset_span ⟨⟨c • U, hcU⟩, rfl⟩
  rw [tensorPow_smul, Matrix.smul_mulVec] at hmem
  have hc' : c ^ Fintype.card (Fin (k + 1)) ≠ 0 := pow_ne_zero _ hc0
  have := (Xsp lam).smul_mem (c ^ Fintype.card (Fin (k + 1)))⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hc', one_smul] at this

include hk hlam in
lemma b4_eq6 : b4 lam = gL k := by
  funext z
  simp only [b4, gL]
  by_cases h : z (Fin.last k) = Fin.last k
  · rw [if_pos ((colStab_iff hk lam hlam z).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((colStab_iff hk lam hlam z).mp h')), if_neg h]

include hk hlam in
lemma phi_eq6 : repState (k + 1) d lam.val =
    (c0 lam * (k.factorial : ℂ)) • (antisymOn d (firstK (k + 1) k) *ᵥ ew lam) := by
  rw [repState_eq, b4_eq6 hk lam hlam, ← Tm_aL]
  have : gL k = (k.factorial : ℂ) • aL k := by
    unfold aL
    rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero k), one_smul]
  rw [this, Tm_smul', Matrix.smul_mulVec, smul_smul]

lemma tensorPow_antisym (M : Matrix (Fin d) (Fin d) ℂ) :
    tensorPow (ι := Fin (k + 1)) M * antisymOn d (firstK (k + 1) k) =
      antisymOn d (firstK (k + 1) k) * tensorPow (ι := Fin (k + 1)) M := by
  rw [← Tm_aL, tensorPow_Tm]

include hk hlam in
lemma A_tensorPow_ew_mem (U : Matrix (Fin d) (Fin d) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    antisymOn d (firstK (k + 1) k) *ᵥ (tensorPow (ι := Fin (k + 1)) U *ᵥ ew lam) ∈ Xsp lam := by
  have hc : c0 lam * (k.factorial : ℂ) ≠ 0 :=
    mul_ne_zero (c0_ne lam) (by exact_mod_cast Nat.factorial_ne_zero k)
  have h1 : antisymOn d (firstK (k + 1) k) *ᵥ ew lam =
      (c0 lam * (k.factorial : ℂ))⁻¹ • repState (k + 1) d lam.val := by
    rw [phi_eq6 hk lam hlam, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [Matrix.mulVec_mulVec, ← tensorPow_antisym, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul]
  exact (Xsp lam).smul_mem _ (mem_X_unitary hk lam hlam U hU)

/-- the middle-qudit pattern: `x` on positions other than `0` and `k`, `f₀` on `0` and `k` -/
def Tv (f0 : Fin d → ℂ) (x : Fin (k + 1) → Fin d) : Vec (k + 1) d :=
  fun y => ∏ p : Fin (k + 1),
    (if p = 0 ∨ p = Fin.last k then f0 (y p) else (if y p = x p then 1 else 0))

include hk hlam in
lemma Tv_mem (f0 : EuclideanSpace ℂ (Fin d)) (hf0 : ‖f0‖ = 1) (x : Fin (k + 1) → Fin d)
    (hdist : ∀ p q : Fin (k + 1), p ≠ 0 → p ≠ Fin.last k → q ≠ 0 → q ≠ Fin.last k → p ≠ q →
      x p ≠ x q)
    (horth : ∀ p : Fin (k + 1), p ≠ 0 → p ≠ Fin.last k → f0 (x p) = 0) :
    antisymOn d (firstK (k + 1) k) *ᵥ Tv f0 x ∈ Xsp lam := by
  have hkd := hkd6 hk lam hlam
  -- the columns
  let v : Fin d → EuclideanSpace ℂ (Fin d) := fun j =>
    if j.val = 0 then f0 else
      if hj : j.val < k then EuclideanSpace.single (x ⟨j.val, by omega⟩) 1 else 0
  have hv : Orthonormal ℂ ({j : Fin d | j.val < k}.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.domRestrict_apply, Subtype.mk.injEq]
    have hi' : i.val < k := hi
    have hj' : j.val < k := hj
    by_cases hi0 : i.val = 0
    · by_cases hj0 : j.val = 0
      · have hij : i = j := Fin.ext (by omega)
        subst hij
        simp only [v, if_pos hi0, if_true]
        rw [inner_self_eq_norm_sq_to_K, hf0]
        simp
      · have hij : i ≠ j := fun h => hj0 (by rw [← h]; exact hi0)
        simp only [v, if_pos hi0, if_neg hj0, dif_pos hj', if_neg hij]
        rw [EuclideanSpace.inner_single_right]
        have := horth ⟨j.val, by omega⟩ (fun h => hj0 (by simpa using congrArg Fin.val h))
          (fun h => by have := congrArg Fin.val h; simp at this; omega)
        rw [this]; simp
    · by_cases hj0 : j.val = 0
      · have hij : i ≠ j := fun h => hi0 (by rw [h]; exact hj0)
        simp only [v, if_neg hi0, dif_pos hi', if_pos hj0, if_neg hij]
        rw [EuclideanSpace.inner_single_left]
        have := horth ⟨i.val, by omega⟩ (fun h => hi0 (by simpa using congrArg Fin.val h))
          (fun h => by have := congrArg Fin.val h; simp at this; omega)
        rw [this]; simp
      · simp only [v, if_neg hi0, dif_pos hi', if_neg hj0, dif_pos hj']
        rw [EuclideanSpace.inner_single_left, EuclideanSpace.single_apply]
        by_cases hij : i = j
        · subst hij; simp
        · rw [if_neg hij]
          have hne := hdist ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
            (fun h => hi0 (by simpa using congrArg Fin.val h))
            (fun h => by have := congrArg Fin.val h; simp at this; omega)
            (fun h => hj0 (by simpa using congrArg Fin.val h))
            (fun h => by have := congrArg Fin.val h; simp at this; omega)
            (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
          rw [if_neg (fun h => hne h)]
          simp
  obtain ⟨U, hU, hUv⟩ := exists_unitary_cols k v hv
  have hT : tensorPow (ι := Fin (k + 1)) U *ᵥ ew lam = Tv f0 x := by
    unfold ew
    rw [tensorPow_basis]
    funext y
    unfold Tv
    apply Finset.prod_congr rfl
    intro p _
    have hw : (w4 lam p : ℕ) = rowOf lam.val p.val := rfl
    by_cases hp : p = Fin.last k
    · have hw0 : (w4 lam p : ℕ) = 0 := by
        rw [hw, hp, Fin.val_last, rowOf_k hk lam hlam]
      rw [if_pos (Or.inr hp), hUv _ (by omega)]
      simp only [v, if_pos hw0]
    · have hpk : p.val < k := by
        have := p.isLt
        have : p.val ≠ k := fun h => hp (Fin.ext (by simpa using h))
        omega
      have hwp : (w4 lam p : ℕ) = p.val := by rw [hw, rowOf_lt' hk lam hlam hpk]
      rw [hUv _ (by omega)]
      by_cases hp0 : p = 0
      · have hw0 : (w4 lam p : ℕ) = 0 := by rw [hwp, hp0]; rfl
        rw [if_pos (Or.inl hp0)]
        simp only [v, if_pos hw0]
      · have hpv : p.val ≠ 0 := fun h => hp0 (Fin.ext h)
        rw [if_neg (fun h => h.elim hp0 hp)]
        simp only [v, hwp, if_neg hpv, dif_pos hpk]
        rw [EuclideanSpace.single_apply]
        try (have : (⟨p.val, by omega⟩ : Fin (k + 1)) = p := Fin.ext rfl; rw [this])
  rw [← hT]
  exact A_tensorPow_ew_mem hk lam hlam U hU

end Span6

section Case6

variable {k d : ℕ} (hk : 1 ≤ k) (lam : Partition d (k + 1))
  (hlam : lam.val.rowLens = 2 :: List.replicate (k - 1) 1)

/-- basis vectors -/
def eb (x : Fin (k + 1) → Fin d) : Vec (k + 1) d := fun y => if y = x then 1 else 0

lemma P_eb (π : Equiv.Perm (Fin (k + 1))) (x : Fin (k + 1) → Fin d) :
    tensorPermutation d (k + 1) π *ᵥ eb x = eb (x ∘ π.symm) := by
  funext y
  rw [P_mulVec']
  unfold eb
  have : y ∘ π = x ↔ y = x ∘ π.symm := by
    constructor
    · intro h; rw [← h]; funext i; simp
    · intro h; rw [h]; funext i; simp
  by_cases h : y ∘ π = x
  · rw [if_pos h, if_pos (this.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (this.mpr h'))]

lemma A_eb_swap {i j : Fin (k + 1)} (hij : i ≠ j) (hi : i ≠ Fin.last k) (hj : j ≠ Fin.last k)
    (x : Fin (k + 1) → Fin d) :
    antisymOn d (firstK (k + 1) k) *ᵥ eb (x ∘ Equiv.swap i j) =
      -(antisymOn d (firstK (k + 1) k) *ᵥ eb x) := by
  have hσ : Equiv.swap i j (Fin.last k) = Fin.last k :=
    Equiv.swap_apply_of_ne_of_ne (Ne.symm hi) (Ne.symm hj)
  have h1 : eb (x ∘ Equiv.swap i j) = tensorPermutation d (k + 1) (Equiv.swap i j) *ᵥ eb x := by
    rw [P_eb, Equiv.symm_swap]
  rw [h1, Matrix.mulVec_mulVec, A_P hσ, Matrix.smul_mulVec]
  simp [sg, Equiv.Perm.sign_swap hij]

lemma A_eb_zero {i j : Fin (k + 1)} (hij : i ≠ j) (hi : i ≠ Fin.last k) (hj : j ≠ Fin.last k)
    (x : Fin (k + 1) → Fin d) (hx : x i = x j) :
    antisymOn d (firstK (k + 1) k) *ᵥ eb x = 0 := by
  have hxs : x ∘ Equiv.swap i j = x := by
    funext p
    simp only [Function.comp_apply]
    by_cases hpi : p = i
    · rw [hpi, Equiv.swap_apply_left, hx]
    · by_cases hpj : p = j
      · rw [hpj, Equiv.swap_apply_right, hx]
      · rw [Equiv.swap_apply_of_ne_of_ne hpi hpj]
  have := A_eb_swap hij hi hj x
  rw [hxs] at this
  have h2 : (2 : ℂ) • (antisymOn d (firstK (k + 1) k) *ᵥ eb x) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [this]
    rw [neg_add_cancel]
  rcases smul_eq_zero.mp h2 with h | h
  · norm_num at h
  · exact h

/-- the qudit pattern product splits off the two outer qudits -/
lemma prod_split (F : Fin (k + 1) → ℂ) (G : Fin (k + 1) → ℂ) (hk : 1 ≤ k) :
    (∏ p : Fin (k + 1), (if p = 0 ∨ p = Fin.last k then F p else G p)) =
      F 0 * F (Fin.last k) * ∏ p : Fin (k + 1), (if p = 0 ∨ p = Fin.last k then 1 else G p) := by
  have hne : (0 : Fin (k + 1)) ≠ Fin.last k := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have e : ∀ p : Fin (k + 1), (if p = 0 ∨ p = Fin.last k then F p else G p) =
      (if p = 0 ∨ p = Fin.last k then F p else 1) *
        (if p = 0 ∨ p = Fin.last k then 1 else G p) := by
    intro p; split_ifs <;> ring
  simp_rw [e]
  rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one]
  have hf : (Finset.univ.filter fun p : Fin (k + 1) => p = 0 ∨ p = Fin.last k) =
      {0, Fin.last k} := by
    ext p; simp
  rw [hf, Finset.prod_pair hne]

lemma eb_split (hk : 1 ≤ k) (x : Fin (k + 1) → Fin d) (y : Fin (k + 1) → Fin d) :
    eb x y = (if y 0 = x 0 then 1 else 0) * (if y (Fin.last k) = x (Fin.last k) then 1 else 0) *
      ∏ p : Fin (k + 1), (if p = 0 ∨ p = Fin.last k then 1 else (if y p = x p then 1 else 0)) := by
  have h1 : eb x y = ∏ p : Fin (k + 1), (if y p = x p then (1 : ℂ) else 0) := by
    unfold eb
    by_cases h : y = x
    · rw [if_pos h]; simp [h]
    · rw [if_neg h]
      have : ∃ p, y p ≠ x p := by
        by_contra h'; push Not at h'; exact h (funext h')
      obtain ⟨p, hp⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ p) (if_neg hp)]
  rw [h1, ← prod_split (fun p => if y p = x p then (1 : ℂ) else 0)
    (fun p => if y p = x p then (1 : ℂ) else 0) hk]
  apply Finset.prod_congr rfl
  intro p _
  split_ifs <;> rfl

lemma Tv_split (hk : 1 ≤ k) (f0 : Fin d → ℂ) (x : Fin (k + 1) → Fin d) (y : Fin (k + 1) → Fin d) :
    Tv f0 x y = f0 (y 0) * f0 (y (Fin.last k)) *
      ∏ p : Fin (k + 1), (if p = 0 ∨ p = Fin.last k then 1 else (if y p = x p then 1 else 0)) := by
  unfold Tv
  exact prod_split (fun p => f0 (y p)) (fun p => if y p = x p then 1 else 0) hk

end Case6

section Main6

variable {k d : ℕ} (hk : 1 ≤ k) (lam : Partition d (k + 1))
  (hlam : lam.val.rowLens = 2 :: List.replicate (k - 1) 1)

lemma single_fun (a z : Fin d) :
    (EuclideanSpace.single a (1 : ℂ) : Fin d → ℂ) z = if z = a then 1 else 0 := by
  rw [EuclideanSpace.single_apply]

include hk hlam in
/-- a basis vector with equal outer entries `a` and distinct middle entries different from `a` -/
lemma good_mem (x : Fin (k + 1) → Fin d) (h0l : x 0 = x (Fin.last k))
    (hdist : ∀ p q : Fin (k + 1), p ≠ 0 → p ≠ Fin.last k → q ≠ 0 → q ≠ Fin.last k → p ≠ q →
      x p ≠ x q)
    (ha : ∀ p : Fin (k + 1), p ≠ 0 → p ≠ Fin.last k → x p ≠ x 0) :
    antisymOn d (firstK (k + 1) k) *ᵥ eb x ∈ Xsp lam := by
  have he : eb x = Tv (EuclideanSpace.single (x 0) (1 : ℂ)) x := by
    funext y
    rw [eb_split hk, Tv_split hk, single_fun, single_fun, ← h0l]
  rw [he]
  apply Tv_mem hk lam hlam
  · rw [EuclideanSpace.norm_single]; simp
  · exact hdist
  · intro p hp0 hpl
    rw [single_fun, if_neg (ha p hp0 hpl)]

lemma comp_swap_mid (x : Fin (k + 1) → Fin d) (p : Fin (k + 1)) (hp0 : p ≠ 0)
    (hpl : p ≠ Fin.last k) : (x ∘ Equiv.swap 0 (Fin.last k)) p = x p := by
  simp only [Function.comp_apply]
  rw [Equiv.swap_apply_of_ne_of_ne hp0 hpl]

include hk hlam in
lemma mem_main (x : Fin (k + 1) → Fin d) :
    antisymOn d (firstK (k + 1) k) *ᵥ (symPair d (0 : Fin (k + 1)) (Fin.last k) *ᵥ eb x) ∈
      Xsp lam := by
  have hl0 : (0 : Fin (k + 1)) ≠ Fin.last k := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  set τ := Equiv.swap (0 : Fin (k + 1)) (Fin.last k) with hτ
  have hs : symPair d (0 : Fin (k + 1)) (Fin.last k) *ᵥ eb x =
      (1 / 2 : ℂ) • (eb x + eb (x ∘ τ)) := by
    rw [symPair_eq, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, P_eb,
      Equiv.symm_swap]
  rw [hs, Matrix.mulVec_smul, Matrix.mulVec_add]
  apply Submodule.smul_mem
  set A := antisymOn d (firstK (k + 1) k) with hA
  have hτ0 : (x ∘ τ) 0 = x (Fin.last k) := by
    simp only [hτ, Function.comp_apply, Equiv.swap_apply_left]
  have hτl : (x ∘ τ) (Fin.last k) = x 0 := by
    simp only [hτ, Function.comp_apply, Equiv.swap_apply_right]
  have hτm : ∀ p, p ≠ 0 → p ≠ Fin.last k → (x ∘ τ) p = x p := fun p hp0 hpl =>
    comp_swap_mid x p hp0 hpl
  by_cases hdist : ∀ p q : Fin (k + 1), p ≠ 0 → p ≠ Fin.last k → q ≠ 0 → q ≠ Fin.last k →
      p ≠ q → x p ≠ x q
  · by_cases ha : ∃ j : Fin (k + 1), j ≠ 0 ∧ j ≠ Fin.last k ∧ x j = x 0
    · obtain ⟨j, hj0, hjl, hj⟩ := ha
      have hA0 : A *ᵥ eb x = 0 := A_eb_zero (Ne.symm hj0) hl0 hjl x hj.symm
      by_cases hb : ∃ j' : Fin (k + 1), j' ≠ 0 ∧ j' ≠ Fin.last k ∧ x j' = x (Fin.last k)
      · obtain ⟨j', hj'0, hj'l, hj'⟩ := hb
        have hB0 : A *ᵥ eb (x ∘ τ) = 0 := by
          apply A_eb_zero (Ne.symm hj'0) hl0 hj'l
          rw [hτ0, hτm j' hj'0 hj'l, hj']
        rw [hA0, hB0, add_zero]
        exact Submodule.zero_mem _
      · push Not at hb
        have hsw := A_eb_swap (Ne.symm hj0) hl0 hjl (x ∘ τ)
        rw [hA0, zero_add, ← neg_neg (A *ᵥ eb (x ∘ τ)), ← hsw]
        apply Submodule.neg_mem
        have v0 : ((x ∘ τ) ∘ Equiv.swap 0 j) 0 = x 0 := by
          show (x ∘ τ) (Equiv.swap 0 j 0) = x 0
          rw [Equiv.swap_apply_left, hτm j hj0 hjl, hj]
        have vl : ((x ∘ τ) ∘ Equiv.swap 0 j) (Fin.last k) = x 0 := by
          show (x ∘ τ) (Equiv.swap 0 j (Fin.last k)) = x 0
          rw [Equiv.swap_apply_of_ne_of_ne hl0.symm (Ne.symm hjl), hτl]
        have vj : ((x ∘ τ) ∘ Equiv.swap 0 j) j = x (Fin.last k) := by
          show (x ∘ τ) (Equiv.swap 0 j j) = _
          rw [Equiv.swap_apply_right, hτ0]
        have vm : ∀ p, p ≠ 0 → p ≠ Fin.last k → p ≠ j → ((x ∘ τ) ∘ Equiv.swap 0 j) p = x p := by
          intro p hp0 hpl hpj
          show (x ∘ τ) (Equiv.swap 0 j p) = x p
          rw [Equiv.swap_apply_of_ne_of_ne hp0 hpj, hτm p hp0 hpl]
        apply good_mem hk lam hlam
        · rw [v0, vl]
        · intro p q hp0 hpl hq0 hql hpq
          by_cases hpj : p = j
          · subst hpj
            rw [vj, vm q hq0 hql (Ne.symm hpq)]
            exact fun h => hb q hq0 hql h.symm
          · by_cases hqj : q = j
            · subst hqj
              rw [vj, vm p hp0 hpl hpj]
              exact hb p hp0 hpl
            · rw [vm p hp0 hpl hpj, vm q hq0 hql hqj]
              exact hdist p q hp0 hpl hq0 hql hpq
        · intro p hp0 hpl
          rw [v0]
          by_cases hpj : p = j
          · subst hpj
            rw [vj]
            intro h; exact hb p hp0 hpl (by rw [hj, h])
          · rw [vm p hp0 hpl hpj, ← hj]
            exact hdist p j hp0 hpl hj0 hjl hpj
    · push Not at ha
      by_cases hb : ∃ j' : Fin (k + 1), j' ≠ 0 ∧ j' ≠ Fin.last k ∧ x j' = x (Fin.last k)
      · obtain ⟨j', hj'0, hj'l, hj'⟩ := hb
        have hB0 : A *ᵥ eb (x ∘ τ) = 0 := by
          apply A_eb_zero (Ne.symm hj'0) hl0 hj'l
          rw [hτ0, hτm j' hj'0 hj'l, hj']
        have hsw := A_eb_swap (Ne.symm hj'0) hl0 hj'l x
        rw [hB0, add_zero, ← neg_neg (A *ᵥ eb x), ← hsw]
        apply Submodule.neg_mem
        have v0 : (x ∘ Equiv.swap 0 j') 0 = x (Fin.last k) := by
          show x (Equiv.swap 0 j' 0) = _
          rw [Equiv.swap_apply_left, hj']
        have vl : (x ∘ Equiv.swap 0 j') (Fin.last k) = x (Fin.last k) := by
          show x (Equiv.swap 0 j' (Fin.last k)) = _
          rw [Equiv.swap_apply_of_ne_of_ne hl0.symm (Ne.symm hj'l)]
        have vj : (x ∘ Equiv.swap 0 j') j' = x 0 := by
          show x (Equiv.swap 0 j' j') = _
          rw [Equiv.swap_apply_right]
        have vm : ∀ p, p ≠ 0 → p ≠ Fin.last k → p ≠ j' → (x ∘ Equiv.swap 0 j') p = x p := by
          intro p hp0 hpl hpj
          show x (Equiv.swap 0 j' p) = x p
          rw [Equiv.swap_apply_of_ne_of_ne hp0 hpj]
        apply good_mem hk lam hlam
        · rw [v0, vl]
        · intro p q hp0 hpl hq0 hql hpq
          by_cases hpj : p = j'
          · subst hpj
            rw [vj, vm q hq0 hql (Ne.symm hpq)]
            exact fun h => ha q hq0 hql h.symm
          · by_cases hqj : q = j'
            · subst hqj
              rw [vj, vm p hp0 hpl hpj]
              exact ha p hp0 hpl
            · rw [vm p hp0 hpl hpj, vm q hq0 hql hqj]
              exact hdist p q hp0 hpl hq0 hql hpq
        · intro p hp0 hpl
          rw [v0]
          by_cases hpj : p = j'
          · subst hpj
            rw [vj]
            intro h; exact ha p hp0 hpl (by rw [hj', h])
          · rw [vm p hp0 hpl hpj, ← hj']
            exact hdist p j' hp0 hpl hj'0 hj'l hpj
      · push Not at hb
        by_cases hab : x 0 = x (Fin.last k)
        · have hxx : x ∘ τ = x := by
            funext p
            by_cases hp0 : p = 0
            · rw [hp0, hτ0, hab]
            · by_cases hpl : p = Fin.last k
              · rw [hpl, hτl, hab]
              · exact hτm p hp0 hpl
          rw [hxx, ← two_smul ℂ (A *ᵥ eb x)]
          apply Submodule.smul_mem
          exact good_mem hk lam hlam x hab hdist ha
        · -- polarization
          set a := x 0
          set b := x (Fin.last k)
          set t : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with ht
          have ht2 : t * t = 1 / 2 := by
            rw [ht, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
            push_cast; ring
          let hv : EuclideanSpace ℂ (Fin d) :=
            t • (EuclideanSpace.single a (1 : ℂ) + EuclideanSpace.single b 1)
          have hvfun : ∀ z, (hv : Fin d → ℂ) z =
              t * ((if z = a then 1 else 0) + (if z = b then 1 else 0)) := by
            intro z
            simp only [hv, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
            rw [single_fun, single_fun]
          have hpol : eb x + eb (x ∘ τ) = (2 : ℂ) • Tv hv x -
              Tv (EuclideanSpace.single a (1 : ℂ)) x - Tv (EuclideanSpace.single b (1 : ℂ)) x := by
            funext y
            have hmid : (∏ p : Fin (k + 1), (if p = 0 ∨ p = Fin.last k then (1 : ℂ) else
                (if y p = (x ∘ τ) p then 1 else 0))) =
                ∏ p : Fin (k + 1), (if p = 0 ∨ p = Fin.last k then (1 : ℂ) else
                  (if y p = x p then 1 else 0)) := by
              apply Finset.prod_congr rfl
              intro p _
              by_cases hp : p = 0 ∨ p = Fin.last k
              · rw [if_pos hp, if_pos hp]
              · push Not at hp
                have hn : ¬(p = 0 ∨ p = Fin.last k) := fun h => h.elim hp.1 hp.2
                rw [if_neg hn, if_neg hn, hτm p hp.1 hp.2]
            simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            rw [eb_split hk, eb_split hk, hmid, Tv_split hk, Tv_split hk, Tv_split hk, hvfun, hvfun,
              single_fun, single_fun, single_fun, single_fun, hτ0, hτl]
            have hab' : b ≠ a := fun h => hab h.symm
            try rw [show x 0 = a from rfl]
            try rw [show x (Fin.last k) = b from rfl]
            set M := ∏ p : Fin (k + 1), (if p = 0 ∨ p = Fin.last k then (1 : ℂ) else
              (if y p = x p then 1 else 0)) with hM
            by_cases h1 : y 0 = a <;> by_cases h2 : y (Fin.last k) = a <;>
              by_cases h3 : y 0 = b <;> by_cases h4 : y (Fin.last k) = b <;>
              (try simp only [h1, h2, h3, h4, hab, hab', eq_self_iff_true, if_true, if_false]) <;>
              first
                | (exfalso; exact hab (h1.symm.trans h3))
                | (exfalso; exact hab (h2.symm.trans h4))
                | ring1
                | linear_combination (-(2 : ℂ) * M) * ht2
          have hmid_dist := hdist
          have hTa : A *ᵥ Tv (EuclideanSpace.single a (1 : ℂ)) x ∈ Xsp lam := by
            apply Tv_mem hk lam hlam
            · rw [EuclideanSpace.norm_single]; simp
            · exact hdist
            · intro p hp0 hpl; rw [single_fun, if_neg (ha p hp0 hpl)]
          have hTb : A *ᵥ Tv (EuclideanSpace.single b (1 : ℂ)) x ∈ Xsp lam := by
            apply Tv_mem hk lam hlam
            · rw [EuclideanSpace.norm_single]; simp
            · exact hdist
            · intro p hp0 hpl; rw [single_fun, if_neg (hb p hp0 hpl)]
          have hTh : A *ᵥ Tv hv x ∈ Xsp lam := by
            apply Tv_mem hk lam hlam
            · have horth : inner ℂ (EuclideanSpace.single a (1 : ℂ))
                  (EuclideanSpace.single b (1 : ℂ)) = 0 := by
                rw [EuclideanSpace.inner_single_left, single_fun, if_neg (fun h => hab h)]
                simp
              have hn2 : ‖EuclideanSpace.single a (1 : ℂ) + EuclideanSpace.single b 1‖ *
                  ‖EuclideanSpace.single a (1 : ℂ) + EuclideanSpace.single b 1‖ = 2 := by
                rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth,
                  EuclideanSpace.norm_single, EuclideanSpace.norm_single]
                norm_num
              have hn : ‖EuclideanSpace.single a (1 : ℂ) + EuclideanSpace.single b 1‖ =
                  Real.sqrt 2 := by
                rw [← hn2, Real.sqrt_mul_self (norm_nonneg _)]
              simp only [hv]
              rw [norm_smul, hn, ht, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (by positivity)]
              field_simp
            · exact hdist
            · intro p hp0 hpl
              rw [hvfun, if_neg (ha p hp0 hpl), if_neg (hb p hp0 hpl)]
              ring
          rw [← Matrix.mulVec_add, hpol, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul]
          exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ hTh) hTa) hTb
  · push Not at hdist
    obtain ⟨p, q, hp0, hpl, hq0, hql, hpq, hx⟩ := hdist
    have hA0 : A *ᵥ eb x = 0 := A_eb_zero hpq hpl hql x hx
    have hB0 : A *ᵥ eb (x ∘ τ) = 0 := by
      apply A_eb_zero hpq hpl hql
      rw [hτm p hp0 hpl, hτm q hq0 hql, hx]
    rw [hA0, hB0, add_zero]
    exact Submodule.zero_mem _

end Main6

section Final6

variable {k d : ℕ} (hk : 1 ≤ k) (lam : Partition d (k + 1))
  (hlam : lam.val.rowLens = 2 :: List.replicate (k - 1) 1)

lemma A_idem6 : antisymOn d (firstK (k + 1) k) * antisymOn d (firstK (k + 1) k) =
    antisymOn d (firstK (k + 1) k) := by
  rw [← Tm_aL, ← Tm_cv, aL_sq]

include hk hlam in
lemma A_phi6 : antisymOn d (firstK (k + 1) k) *ᵥ repState (k + 1) d lam.val =
    repState (k + 1) d lam.val := by
  rw [phi_eq6 hk lam hlam, Matrix.mulVec_smul, Matrix.mulVec_mulVec, A_idem6]

lemma mem_range_idem {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m ℂ)
    (hM : M * M = M) (w : m → ℂ) :
    w ∈ LinearMap.range (Matrix.mulVecLin M) ↔ M *ᵥ w = w := by
  constructor
  · rintro ⟨u, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hM]
  · intro h
    exact ⟨w, by rw [Matrix.mulVecLin_apply, h]⟩

lemma tensorPow_iso (M : Matrix (Fin d) (Fin d) ℂ) :
    tensorPow (ι := Fin (k + 1)) M * isotypicProjector lam =
      isotypicProjector lam * tensorPow (ι := Fin (k + 1)) M := by
  rw [iso_eq, tensorPow_Tm]

include hk hlam in
lemma part_ii : LinearMap.range (Matrix.mulVecLin (isotypicProjector lam)) ⊓
    LinearMap.range (Matrix.mulVecLin (antisymOn d (firstK (k + 1) k))) = Xsp lam := by
  apply le_antisymm
  · rintro v ⟨hv1, hv2⟩
    have hP := (mem_range_idem _ (iso_idem lam) v).mp hv1
    have hA := (mem_range_idem _ A_idem6 v).mp hv2
    rw [key_vec hk lam hlam v hP hA]
    apply Submodule.smul_mem
    have hdec : v = ∑ x, v x • eb x := by
      funext y
      simp only [eb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      simp
    rw [hdec, Matrix.mulVec_sum, Matrix.mulVec_sum]
    apply Submodule.sum_mem
    intro x _
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
    exact Submodule.smul_mem _ _ (mem_main hk lam hlam x)
  · unfold Xsp
    rw [Submodule.span_le]
    rintro _ ⟨U, rfl⟩
    constructor
    · show _ ∈ LinearMap.range (Matrix.mulVecLin (isotypicProjector lam))
      rw [mem_range_idem _ (iso_idem lam)]
      rw [Matrix.mulVec_mulVec, ← tensorPow_iso, ← Matrix.mulVec_mulVec, iso_phi]
    · show _ ∈ LinearMap.range (Matrix.mulVecLin (antisymOn d (firstK (k + 1) k)))
      rw [mem_range_idem _ A_idem6]
      rw [Matrix.mulVec_mulVec, ← tensorPow_antisym, ← Matrix.mulVec_mulVec, A_phi6 hk lam hlam]

end Final6

section Conj6

variable {n d : ℕ}

/-- the antisymmetrizer of a set in the group algebra -/
def aSet (S : Finset (Fin n)) : Equiv.Perm (Fin n) → ℂ :=
  ((S.card.factorial : ℂ))⁻¹ • fun σ => if (∀ i, i ∉ S → σ i = i) then sg σ else 0

lemma Tm_aSet (S : Finset (Fin n)) : Tm d (aSet S) = antisymOn d S := by
  unfold antisymOn aSet
  rw [Tm_smul']
  congr 1
  unfold Tm
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro π _
  dsimp only
  by_cases h : ∀ i, i ∉ S → π i = i
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h, zero_smul]

lemma Tm_cj (g : Equiv.Perm (Fin n)) (x : Equiv.Perm (Fin n) → ℂ) :
    Tm d (cj g x) = tensorPermutation d n g * Tm d x * tensorPermutation d n g⁻¹ := by
  have : cj g x = cv (cv (dl g) x) (dl g⁻¹) := by
    rw [cv_dl_right, cv_dl_left]
    funext z
    simp only [cj, inv_inv]
    rfl
  rw [this, Tm_cv, Tm_cv, Tm_dl, Tm_dl]

lemma cj_aSet (S : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    cj π (aSet S) = aSet (S.image π) := by
  funext z
  simp only [cj, aSet, Pi.smul_apply, smul_eq_mul]
  rw [Finset.card_image_of_injective _ π.injective]
  congr 1
  have hiff : (∀ i, i ∉ S → (π⁻¹ * z * π) i = i) ↔ (∀ j, j ∉ S.image π → z j = j) := by
    constructor
    · intro h j hj
      have hj' : π⁻¹ j ∉ S := by
        intro hm; apply hj; exact Finset.mem_image.mpr ⟨π⁻¹ j, hm, by simp⟩
      have := h (π⁻¹ j) hj'
      simp only [Equiv.Perm.mul_apply, pinv_l] at this
      have := congrArg π this
      simpa using this
    · intro h i hi
      have hi' : π i ∉ S.image π := by
        intro hm
        obtain ⟨a, ha, hai⟩ := Finset.mem_image.mp hm
        exact hi (π.injective hai ▸ ha)
      simp only [Equiv.Perm.mul_apply, h (π i) hi', pinv_r]
  have hsg : sg (π⁻¹ * z * π) = sg z := by
    rw [sg_mul, sg_mul, sg_inv]
    have h2 : sg π * sg π = 1 := sgc_mul_self π
    linear_combination (sg z) * h2
  by_cases h : ∀ i, i ∉ S → (π⁻¹ * z * π) i = i
  · rw [if_pos h, if_pos (hiff.mp h), hsg]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

lemma antisym_conj (S : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    antisymOn d (S.image π) =
      tensorPermutation d n π * antisymOn d S * tensorPermutation d n π⁻¹ := by
  rw [← Tm_aSet, ← cj_aSet, Tm_cj, Tm_aSet]

end Conj6

section PartI6

variable {k d : ℕ} (hk : 1 ≤ k) (lam : Partition d (k + 1))
  (hlam : lam.val.rowLens = 2 :: List.replicate (k - 1) 1)

include hk hlam in
lemma part_i (S : Finset (Fin (k + 1))) (π : Equiv.Perm (Fin (k + 1)))
    (hS : (firstK (k + 1) k).image π = S) :
    LinearMap.range (Matrix.mulVecLin (isotypicProjector lam)) ⊓
        LinearMap.range (Matrix.mulVecLin (antisymOn d S)) =
      Submodule.span ℂ (Set.range fun U : Matrix.specialUnitaryGroup (Fin d) ℂ =>
        tensorPow (ι := Fin (k + 1)) (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ
          (P (k + 1) d π *ᵥ repState (k + 1) d lam.val)) := by
  subst hS
  rw [antisym_conj]
  set Pm := tensorPermutation d (k + 1) π with hPm
  set Pi := tensorPermutation d (k + 1) π⁻¹ with hPi
  set A := antisymOn d (firstK (k + 1) k) with hA
  have hPP : Pm * Pi = 1 := by rw [hPm, hPi, T_mul, mul_inv_cancel, T_one']
  have hPP' : Pi * Pm = 1 := by rw [hPm, hPi, T_mul, inv_mul_cancel, T_one']
  have hspan : Submodule.span ℂ (Set.range fun U : Matrix.specialUnitaryGroup (Fin d) ℂ =>
      tensorPow (ι := Fin (k + 1)) (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ
        (P (k + 1) d π *ᵥ repState (k + 1) d lam.val)) =
      Submodule.map (Matrix.mulVecLin Pm) (Xsp lam) := by
    rw [Xsp, Submodule.map_span, ← Set.range_comp]
    congr 1
    congr 1
    funext U
    show tensorPow (ι := Fin (k + 1)) (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ
        (P (k + 1) d π *ᵥ repState (k + 1) d lam.val) =
      Pm *ᵥ (tensorPow (ι := Fin (k + 1)) (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ
        repState (k + 1) d lam.val)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPm, tensorPow_P]
  rw [hspan, ← part_ii hk lam hlam]
  have hidem : (Pm * A * Pi) * (Pm * A * Pi) = Pm * A * Pi := by
    calc (Pm * A * Pi) * (Pm * A * Pi) = Pm * A * (Pi * Pm) * A * Pi := by
          simp only [Matrix.mul_assoc]
      _ = Pm * (A * A) * Pi := by rw [hPP', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Pm * A * Pi := by rw [hA, A_idem6]
  ext w
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := (mem_range_idem _ (iso_idem lam) w).mp h1
    have h2' := (mem_range_idem _ hidem w).mp h2
    refine ⟨Pi *ᵥ w, ⟨?_, ?_⟩, ?_⟩
    · show Pi *ᵥ w ∈ LinearMap.range (Matrix.mulVecLin (isotypicProjector lam))
      rw [mem_range_idem _ (iso_idem lam), Matrix.mulVec_mulVec, hPi, ← iso_comm,
        ← Matrix.mulVec_mulVec, h1']
    · show Pi *ᵥ w ∈ LinearMap.range (Matrix.mulVecLin A)
      rw [mem_range_idem _ A_idem6]
      have := congrArg (fun z => Pi *ᵥ z) h2'
      simp only [Matrix.mulVec_mulVec] at this
      rw [Matrix.mulVec_mulVec]
      rw [← this]
      congr 1
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP', Matrix.one_mul]
    · show Pm *ᵥ (Pi *ᵥ w) = w
      rw [Matrix.mulVec_mulVec, hPP, Matrix.one_mulVec]
  · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
    have h1' := (mem_range_idem _ (iso_idem lam) v).mp h1
    have h2' := (mem_range_idem _ A_idem6 v).mp h2
    constructor
    · show Matrix.mulVecLin Pm v ∈ LinearMap.range (Matrix.mulVecLin (isotypicProjector lam))
      rw [mem_range_idem _ (iso_idem lam), Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hPm,
        ← iso_comm, ← Matrix.mulVec_mulVec, h1']
    · show Matrix.mulVecLin Pm v ∈ LinearMap.range (Matrix.mulVecLin (Pm * A * Pi))
      rw [mem_range_idem _ hidem, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      have : Pm * A * Pi * Pm = Pm * A := by
        rw [Matrix.mul_assoc, hPP', Matrix.mul_one]
      rw [this, ← Matrix.mulVec_mulVec, h2']

end PartI6

section Irr4

variable {n : ℕ}

/-- the star of the group algebra, `x* (g) = conj (x g⁻¹)` -/
def gs (x : Equiv.Perm (Fin n) → ℂ) : Equiv.Perm (Fin n) → ℂ := fun g => star (x g⁻¹)

lemma gs_gs (x : Equiv.Perm (Fin n) → ℂ) : gs (gs x) = x := by
  funext g; simp [gs]

lemma gs_cv (x y : Equiv.Perm (Fin n) → ℂ) : gs (cv x y) = cv (gs y) (gs x) := by
  funext z
  simp only [gs, cv, star_sum, star_mul']
  rw [← Equiv.sum_comp (Equiv.mulLeft z⁻¹)]
  apply Finset.sum_congr rfl
  intro u _
  simp only [Equiv.coe_mulLeft, mul_inv_rev, inv_inv, mul_inv_cancel_right]
  ring

lemma cv_gs_one (x : Equiv.Perm (Fin n) → ℂ) :
    (cv x (gs x)) 1 = ∑ w, ((Complex.normSq (x w) : ℝ) : ℂ) := by
  simp only [cv, gs, mul_one, inv_inv]
  apply Finset.sum_congr rfl
  intro w _
  rw [← Complex.mul_conj]
  rfl

lemma pos_zero (x : Equiv.Perm (Fin n) → ℂ) (h : (cv x (gs x)) 1 = 0) : x = 0 := by
  rw [cv_gs_one] at h
  have h' : ∑ w, Complex.normSq (x w) = 0 := by exact_mod_cast h
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => Complex.normSq_nonneg (x w))).mp h'
  funext w
  exact Complex.normSq_eq_zero.mp (h2 w (Finset.mem_univ _))

lemma zxz_zero (z : Equiv.Perm (Fin n) → ℂ) (h : ∀ x, cv (cv z x) z = 0) : z = 0 := by
  have hgs : gs (cv z (gs z)) = cv z (gs z) := by rw [gs_cv, gs_gs]
  have hsq : cv (cv z (gs z)) (cv z (gs z)) = 0 := by
    rw [show cv (cv z (gs z)) (cv z (gs z)) = cv (cv (cv z (gs z)) z) (gs z) by
      simp only [cv_assoc], h (gs z), cv_zero_left]
  have hh0 : cv z (gs z) = 0 := pos_zero _ (by rw [hgs, hsq]; rfl)
  exact pos_zero z (by rw [hh0]; rfl)

variable {d : ℕ} (lam : Partition d n)

/-- the constant with `|ϕ_λ⟩ = κc · Y|w⟩` -/
def kc : ℂ := c0 lam / ((rowStab n lam.val).card : ℂ)

lemma kc_ne : kc lam ≠ 0 := div_ne_zero (c0_ne lam) (rowStab_card_ne lam)

lemma Yew_ne : Y4 lam *ᵥ ew lam ≠ 0 := by
  intro h
  apply phi_ne lam
  rw [phi_Y, h, smul_zero]

lemma Ymem (W : Submodule ℂ (Vec n d))
    (hinv : ∀ π : Equiv.Perm (Fin n), ∀ w ∈ W, P n d π *ᵥ w ∈ W) {u : Vec n d} (hu : u ∈ W) :
    Y4 lam *ᵥ u ∈ W := by
  unfold Y4 Tm
  rw [Matrix.sum_mulVec]
  apply Submodule.sum_mem
  intro π _
  rw [Matrix.smul_mulVec]
  exact W.smul_mem _ (hinv π u hu)

lemma Y_P_phi (π : Equiv.Perm (Fin n)) :
    ∃ t : ℂ, Y4 lam *ᵥ (P n d π *ᵥ repState n d lam.val) = t • repState n d lam.val := by
  obtain ⟨t, ht⟩ := y4_mid lam (dl π)
  refine ⟨t, ?_⟩
  have h1 : Y4 lam *ᵥ (P n d π *ᵥ (Y4 lam *ᵥ ew lam)) =
      Tm d (cv (cv (y4 lam) (dl π)) (y4 lam)) *ᵥ ew lam := by
    unfold Y4
    simp only [Matrix.mulVec_mulVec, P, ← Tm_dl, ← Tm_cv, cv_assoc]
  rw [phi_Y, Matrix.mulVec_smul, Matrix.mulVec_smul, h1, ht, Tm_smul', Matrix.smul_mulVec,
    smul_comm]
  rfl

lemma Y_span {u : Vec n d}
    (hu : u ∈ Submodule.span ℂ (Set.range fun π : Equiv.Perm (Fin n) =>
      P n d π *ᵥ repState n d lam.val)) :
    ∃ t : ℂ, Y4 lam *ᵥ u = t • repState n d lam.val := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨π, rfl⟩ := hx
    exact Y_P_phi lam π
  | zero => exact ⟨0, by rw [Matrix.mulVec_zero, zero_smul]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [Matrix.mulVec_add, ha, hb, add_smul]⟩
  | smul c x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨c * a, by rw [Matrix.mulVec_smul, ha, smul_smul]⟩

lemma irreducible4 (W : Submodule ℂ (Vec n d))
    (hW : W ≤ Submodule.span ℂ (Set.range fun π : Equiv.Perm (Fin n) =>
      P n d π *ᵥ repState n d lam.val))
    (hinv : ∀ π : Equiv.Perm (Fin n), ∀ w ∈ W, P n d π *ᵥ w ∈ W) :
    W = ⊥ ∨ W = Submodule.span ℂ (Set.range fun π : Equiv.Perm (Fin n) =>
      P n d π *ᵥ repState n d lam.val) := by
  by_cases h : ∃ u ∈ W, Y4 lam *ᵥ u ≠ 0
  · right
    obtain ⟨u, hu, hne⟩ := h
    obtain ⟨t, ht⟩ := Y_span lam (hW hu)
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [zero_smul] at ht
      exact hne ht
    have hφ : repState n d lam.val ∈ W := by
      have := W.smul_mem t⁻¹ (Ymem lam W hinv hu)
      rw [ht, smul_smul, inv_mul_cancel₀ ht0, one_smul] at this
      exact this
    apply le_antisymm hW
    rw [Submodule.span_le]
    rintro _ ⟨π, rfl⟩
    exact hinv π _ hφ
  · left
    push Not at h
    rw [Submodule.eq_bot_iff]
    intro u hu
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hW hu)
    have hu' : u = Tm d c *ᵥ repState n d lam.val := by
      rw [← hc]
      unfold Tm
      rw [Matrix.sum_mulVec]
      apply Finset.sum_congr rfl
      intro π _
      rw [Matrix.smul_mulVec]
      try rfl
    have key : ∀ σ : Equiv.Perm (Fin n), cv (cv (y4 lam) (cv (dl σ) c)) (y4 lam) = 0 := by
      intro σ
      obtain ⟨t, ht⟩ := y4_mid lam (cv (dl σ) c)
      have h1 : Y4 lam *ᵥ (P n d σ *ᵥ u) = 0 := h _ (hinv σ u hu)
      have hX : Y4 lam *ᵥ (P n d σ *ᵥ (Tm d c *ᵥ (Y4 lam *ᵥ ew lam))) =
          Tm d (cv (cv (y4 lam) (cv (dl σ) c)) (y4 lam)) *ᵥ ew lam := by
        unfold Y4
        simp only [Matrix.mulVec_mulVec, P, ← Tm_dl, ← Tm_cv, cv_assoc]
      have h2 : Y4 lam *ᵥ (P n d σ *ᵥ u) =
          kc lam • (Tm d (cv (cv (y4 lam) (cv (dl σ) c)) (y4 lam)) *ᵥ ew lam) := by
        rw [hu', phi_Y, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, hX]
        rfl
      rw [h2, ht, Tm_smul', Matrix.smul_mulVec, smul_smul] at h1
      have : kc lam * t = 0 := by
        rcases smul_eq_zero.mp h1 with h' | h'
        · exact h'
        · exact absurd h' (Yew_ne lam)
      have ht0 : t = 0 := by
        rcases mul_eq_zero.mp this with h' | h'
        · exact absurd h' (kc_ne lam)
        · exact h'
      rw [ht, ht0, zero_smul]
    have key2 : ∀ x : Equiv.Perm (Fin n) → ℂ, cv (cv (y4 lam) (cv x c)) (y4 lam) = 0 := by
      intro x
      rw [decomp x, cv_sum_left, cv_sum_right, cv_sum_left]
      apply Finset.sum_eq_zero
      intro σ _
      rw [cv_smul_left, cv_smul_right, cv_smul_left, key σ, smul_zero]
    have hz : cv c (y4 lam) = 0 := by
      apply zxz_zero
      intro x
      rw [show cv (cv (cv c (y4 lam)) x) (cv c (y4 lam)) =
          cv c (cv (cv (y4 lam) (cv x c)) (y4 lam)) by simp only [cv_assoc], key2 x,
        cv_zero_right]
    rw [hu', phi_Y, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    unfold Y4
    rw [← Tm_cv, hz, Tm_zero', Matrix.zero_mulVec, smul_zero]

end Irr4

section Rel8

variable {k d : ℕ} (hk : 1 ≤ k) (lam : Partition d (k + 1))
  (hlam : lam.val.rowLens = 2 :: List.replicate (k - 1) 1)

lemma cv_bS_dl {σ : Equiv.Perm (Fin (k + 1))} (hσ : σ 0 = 0) :
    cv (bS k) (dl σ) = sg σ • bS k := by
  rw [cv_dl_right]
  funext z
  simp only [bS, Pi.smul_apply, smul_eq_mul]
  have hσ' : σ⁻¹ 0 = 0 := by rw [Equiv.Perm.inv_eq_iff_eq, hσ]
  have hiff : (z * σ⁻¹) 0 = 0 ↔ z 0 = 0 := by
    rw [Equiv.Perm.mul_apply, hσ']
  by_cases h : z 0 = 0
  · rw [if_pos (hiff.mpr h), if_pos h, sg_mul, sg_inv]; ring
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, mul_zero]

lemma A9_P {σ : Equiv.Perm (Fin (k + 1))} (hσ : σ 0 = 0) :
    antisymOn d (S9 k) * tensorPermutation d (k + 1) σ = sg σ • antisymOn d (S9 k) := by
  rw [← Tm_aS, ← Tm_dl d σ, ← Tm_cv]
  unfold aS
  rw [cv_smul_left, cv_bS_dl hσ, smul_comm, Tm_smul']

/-- the cyclic shift `i ↦ i + 1`, `k ↦ 0` -/
abbrev π0 (k : ℕ) : Equiv.Perm (Fin (k + 1)) := finRotate (k + 1)

lemma image_π0 (hk : 1 ≤ k) : (firstK (k + 1) k).image (π0 k) = S9 k := by
  ext j
  simp only [Finset.mem_image, firstK, Finset.mem_filter, Finset.mem_univ, true_and, S9]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hne : i ≠ Fin.last k := fun h => by rw [h] at hi; simp at hi
    rw [coe_finRotate_of_ne_last hne]; omega
  · intro hj
    have hj' : j.val - 1 < k := by have := j.isLt; omega
    refine ⟨⟨j.val - 1, by omega⟩, hj', ?_⟩
    have hne : (⟨j.val - 1, by omega⟩ : Fin (k + 1)) ≠ Fin.last k := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    apply Fin.ext
    rw [coe_finRotate_of_ne_last hne]
    simp only
    omega

lemma π0_symm_zero : (π0 k).symm 0 = Fin.last k := by
  rw [Equiv.symm_apply_eq]
  exact (finRotate_last).symm

lemma π0_symm_succ (c : Fin k) : (π0 k).symm c.succ = c.castSucc := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last c)]
  simp

include hk hlam in
lemma w4_rot (hkd : k ≤ d) : (w4 lam) ∘ (π0 k).symm = Ecfg hkd hk 1 := by
  funext j
  refine Fin.cases ?_ (fun c => ?_) j
  · simp only [Function.comp_apply]
    rw [π0_symm_zero, Ecfg_zero]
    apply Fin.ext
    show rowOf lam.val (Fin.last k).val = 0
    rw [Fin.val_last, rowOf_k hk lam hlam]
  · simp only [Function.comp_apply]
    rw [π0_symm_succ, Ecfg_succ]
    apply Fin.ext
    show rowOf lam.val (c.castSucc).val = _
    rw [Fin.coe_castSucc, rowOf_lt' hk lam hlam c.isLt]
    rfl

lemma A9_conj (hk : 1 ≤ k) : antisymOn d (S9 k) =
    tensorPermutation d (k + 1) (π0 k) * antisymOn d (firstK (k + 1) k) *
      tensorPermutation d (k + 1) (π0 k)⁻¹ := by
  rw [← antisym_conj, image_π0 hk]

include hk hlam in
lemma Pπ0_phi (hkd : k ≤ d) : tensorPermutation d (k + 1) (π0 k) *ᵥ repState (k + 1) d lam.val =
    (c0 lam * (k.factorial : ℂ)) • (antisymOn d (S9 k) *ᵥ eb (Ecfg hkd hk 1)) := by
  rw [phi_eq6 hk lam hlam, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  have hc : tensorPermutation d (k + 1) (π0 k) * antisymOn d (firstK (k + 1) k) =
      antisymOn d (S9 k) * tensorPermutation d (k + 1) (π0 k) := by
    rw [A9_conj hk, Matrix.mul_assoc, T_mul, inv_mul_cancel, T_one', Matrix.mul_one]
  rw [hc, ← Matrix.mulVec_mulVec]
  have he : ew lam = eb (w4 lam) := rfl
  rw [he, P_eb]
  have : (w4 lam) ∘ ⇑(π0 k).symm = Ecfg hkd hk 1 := w4_rot hk lam hlam hkd
  rw [this]

lemma v0f_eq_A (hkd : k ≤ d) (hk : 1 ≤ k) :
    v0f k d = (cc k * (k.factorial : ℂ)) • (antisymOn d (S9 k) *ᵥ eb (Ecfg hkd hk 1)) := by
  have hsum : v0f k d = ∑ σ : Equiv.Perm (Fin k), (cc k * sgc σ) • eb (Ecfg hkd hk σ) := by
    funext y
    have := congrFun (v0_eq hkd hk) y
    simp only [v0f] at this ⊢
    rw [this, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [Pi.smul_apply, eb, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hD : ∀ σ : Equiv.Perm (Fin k),
      (Equiv.Perm.decomposeFin.symm ((0 : Fin (k + 1)), σ))⁻¹ 0 = 0 := by
    intro σ
    rw [Equiv.Perm.inv_eq_iff_eq, Equiv.Perm.decomposeFin_symm_apply_zero]
  have hsgD : ∀ σ : Equiv.Perm (Fin k),
      sg (Equiv.Perm.decomposeFin.symm ((0 : Fin (k + 1)), σ))⁻¹ = sgc σ := by
    intro σ
    rw [sg_inv]
    simp [sg, sgc, Equiv.Perm.decomposeFin.symm_sign]
  have heb : ∀ σ : Equiv.Perm (Fin k), eb (Ecfg hkd hk σ) =
      tensorPermutation d (k + 1) (Equiv.Perm.decomposeFin.symm ((0 : Fin (k + 1)), σ))⁻¹ *ᵥ
        eb (Ecfg hkd hk 1) := by
    intro σ
    rw [P_eb]
    congr 1
    rw [Equiv.Perm.inv_def, Equiv.symm_symm, Ecfg_comp hkd hk 1 σ, one_mul]
  have hA : ∀ σ : Equiv.Perm (Fin k), antisymOn d (S9 k) *ᵥ eb (Ecfg hkd hk σ) =
      sgc σ • (antisymOn d (S9 k) *ᵥ eb (Ecfg hkd hk 1)) := by
    intro σ
    rw [heb σ, Matrix.mulVec_mulVec, A9_P (hD σ), hsgD σ, Matrix.smul_mulVec]
  conv_lhs => rw [← antisym_v0 hkd hk, hsum]
  rw [Matrix.mulVec_sum]
  have e : ∀ σ : Equiv.Perm (Fin k), antisymOn d (S9 k) *ᵥ ((cc k * sgc σ) • eb (Ecfg hkd hk σ)) =
      cc k • (antisymOn d (S9 k) *ᵥ eb (Ecfg hkd hk 1)) := by
    intro σ
    rw [Matrix.mulVec_smul, hA σ, smul_smul]
    congr 1
    rw [mul_assoc, sgc_mul_self, mul_one]
  simp_rw [e]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, mul_comm]

include hk hlam in
lemma v0_rel (hkd : k ≤ d) : v0f k d =
    (cc k / c0 lam) • (tensorPermutation d (k + 1) (π0 k) *ᵥ repState (k + 1) d lam.val) := by
  rw [Pπ0_phi hk lam hlam hkd, v0f_eq_A hkd hk, smul_smul]
  congr 1
  have := c0_ne lam
  field_simp

end Rel8

section Parts8

variable {k d : ℕ} (hk : 1 ≤ k) (lam : Partition d (k + 1))
  (hlam : lam.val.rowLens = 2 :: List.replicate (k - 1) 1)

include hk hlam in
/-- `Π⁻_{S₀} P_σ |ϕ⟩ ∈ ℂ|ϕ⟩` -/
lemma AP_phi (σ : Equiv.Perm (Fin (k + 1))) :
    ∃ β : ℂ, antisymOn d (firstK (k + 1) k) *ᵥ
      (tensorPermutation d (k + 1) σ *ᵥ repState (k + 1) d lam.val) =
        β • repState (k + 1) d lam.val := by
  have hP : isotypicProjector lam *ᵥ repState (k + 1) d lam.val = repState (k + 1) d lam.val :=
    iso_phi lam
  have hA := A_phi6 hk lam hlam
  by_cases hσ : σ (Fin.last k) = Fin.last k
  · refine ⟨sg σ, ?_⟩
    rw [Matrix.mulVec_mulVec, A_P hσ, Matrix.smul_mulVec, hA]
  · set j := σ (Fin.last k) with hj
    set τ := Equiv.swap j (Fin.last k) * σ with hτdef
    have hτ : τ (Fin.last k) = Fin.last k := by
      show (Equiv.swap j (Fin.last k)) (σ (Fin.last k)) = Fin.last k
      rw [← hj, Equiv.swap_apply_left]
    have hστ : σ = Equiv.swap j (Fin.last k) * τ := by
      rw [hτdef, ← mul_assoc, Equiv.swap_mul_self, one_mul]
    refine ⟨sg τ * ((k : ℂ))⁻¹, ?_⟩
    rw [hστ, ← T_mul, ← Matrix.mulVec_mulVec]
    have h1 : tensorPermutation d (k + 1) τ *ᵥ repState (k + 1) d lam.val =
        sg τ • repState (k + 1) d lam.val := by
      conv_lhs => rw [← hA]
      rw [Matrix.mulVec_mulVec, P_A hτ, Matrix.smul_mulVec, hA]
    rw [h1, Matrix.mulVec_smul, Matrix.mulVec_smul,
      A_swap_v hk lam hlam _ hP hA j hσ, smul_smul]

/-- the span `V = span{P_π v₀}` -/
def V8 (k d : ℕ) : Submodule ℂ (Vec (k + 1) d) :=
  Submodule.span ℂ (Set.range fun π : Equiv.Perm (Fin (k + 1)) => P (k + 1) d π *ᵥ v0f k d)

lemma v0_mem_V8 : v0f k d ∈ V8 k d := by
  have : P (k + 1) d 1 *ᵥ v0f k d = v0f k d := by
    show tensorPermutation d (k + 1) 1 *ᵥ v0f k d = v0f k d
    rw [T_one', Matrix.one_mulVec]
  rw [← this]
  exact Submodule.subset_span ⟨1, rfl⟩

lemma V8_inv (g : Equiv.Perm (Fin (k + 1))) (ω : Vec (k + 1) d) (hω : ω ∈ V8 k d) :
    P (k + 1) d g *ᵥ ω ∈ V8 k d := by
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨π, rfl⟩ := hx
    show tensorPermutation d (k + 1) g *ᵥ (tensorPermutation d (k + 1) π *ᵥ v0f k d) ∈ V8 k d
    rw [Matrix.mulVec_mulVec, T_mul]
    exact Submodule.subset_span ⟨g * π, rfl⟩
  | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ a hx

lemma s_V8 (ω : Vec (k + 1) d) (hω : ω ∈ V8 k d) :
    symPair d (0 : Fin (k + 1)) (o1 hk) *ᵥ ω ∈ V8 k d := by
  rw [symPair_eq, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ hω (V8_inv _ ω hω))

include hk hlam in
lemma iso_v0 : isotypicProjector lam *ᵥ v0f k d = v0f k d := by
  have hkd := hkd6 hk lam hlam
  rw [v0_rel hk lam hlam hkd, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← iso_comm,
    ← Matrix.mulVec_mulVec, iso_phi]

include hk hlam in
lemma V8_le_span : V8 k d ≤ Submodule.span ℂ (Set.range fun π : Equiv.Perm (Fin (k + 1)) =>
    P (k + 1) d π *ᵥ repState (k + 1) d lam.val) := by
  have hkd := hkd6 hk lam hlam
  rw [V8, Submodule.span_le]
  rintro _ ⟨π, rfl⟩
  show tensorPermutation d (k + 1) π *ᵥ v0f k d ∈ _
  rw [v0_rel hk lam hlam hkd, Matrix.mulVec_smul, Matrix.mulVec_mulVec, T_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨π * π0 k, rfl⟩)

include hk hlam in
lemma V8_le_range : V8 k d ≤ LinearMap.range (Matrix.mulVecLin (isotypicProjector lam)) := by
  rw [V8, Submodule.span_le]
  rintro _ ⟨π, rfl⟩
  show tensorPermutation d (k + 1) π *ᵥ v0f k d ∈ LinearMap.range _
  rw [mem_range_idem _ (iso_idem lam), Matrix.mulVec_mulVec, ← iso_comm, ← Matrix.mulVec_mulVec,
    iso_v0 hk lam hlam]

lemma cc_ne (k : ℕ) : cc k ≠ 0 := by
  unfold cc
  apply inv_ne_zero
  have : 0 < Real.sqrt (k.factorial : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos k)
  exact_mod_cast this.ne'

lemma v0f_E1 (hkd : k ≤ d) (hk : 1 ≤ k) : v0f k d (Ecfg hkd hk 1) = cc k := by
  have := congrFun (v0_eq hkd hk) (Ecfg hkd hk 1)
  simp only [v0f] at this ⊢
  rw [this, Finset.sum_eq_single 1]
  · rw [if_pos rfl]; simp [sgc]
  · intro σ _ hσ
    rw [if_neg (fun h => hσ ((Ecfg_injective hkd hk h).symm))]
  · simp

lemma v0_ne (hkd : k ≤ d) (hk : 1 ≤ k) : v0f k d ≠ 0 := by
  intro h
  have := v0f_E1 hkd hk
  rw [h] at this
  exact cc_ne k this.symm

lemma sv0_ne (hkd : k ≤ d) (hk : 1 ≤ k) :
    symPair d (0 : Fin (k + 1)) (o1 hk) *ᵥ v0f k d ≠ 0 := by
  intro h
  have h1 := congrFun h (Ecfg hkd hk 1)
  rw [symPair_eq, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Pi.smul_apply,
    Pi.add_apply, P_mulVec'] at h1
  have hfix : Ecfg hkd hk 1 ∘ Equiv.swap 0 (o1 hk) = Ecfg hkd hk 1 := by
    funext i
    simp only [Function.comp_apply]
    have h01 : Ecfg hkd hk 1 0 = Ecfg hkd hk 1 (o1 hk) := by
      have : o1 hk = (⟨0, by omega⟩ : Fin k).succ := Fin.ext (by simp [o1])
      rw [this, Ecfg_zero, Ecfg_succ]
      apply Fin.ext
      simp [emb]
    by_cases hi0 : i = 0
    · rw [hi0, Equiv.swap_apply_left, ← h01]
    · by_cases hi1 : i = o1 hk
      · rw [hi1, Equiv.swap_apply_right, h01]
      · rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
  rw [hfix, v0f_E1 hkd hk, smul_eq_mul] at h1
  have : (1 / 2 : ℂ) * (cc k + cc k) = cc k := by ring
  rw [this] at h1
  exact cc_ne k h1

include hk hlam in
lemma A9_V8 (ω : Vec (k + 1) d) (hω : ω ∈ V8 k d) :
    ∃ α : ℂ, antisymOn d (S9 k) *ᵥ ω = α • v0f k d := by
  have hkd := hkd6 hk lam hlam
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨π, rfl⟩ := hx
    obtain ⟨β, hβ⟩ := AP_phi hk lam hlam ((π0 k)⁻¹ * π * π0 k)
    refine ⟨β, ?_⟩
    show antisymOn d (S9 k) *ᵥ (tensorPermutation d (k + 1) π *ᵥ v0f k d) = β • v0f k d
    rw [v0_rel hk lam hlam hkd, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, A9_conj hk, smul_comm]
    congr 1
    have e : tensorPermutation d (k + 1) (π0 k) * antisymOn d (firstK (k + 1) k) *
        tensorPermutation d (k + 1) (π0 k)⁻¹ * tensorPermutation d (k + 1) π *
          tensorPermutation d (k + 1) (π0 k) =
        tensorPermutation d (k + 1) (π0 k) * (antisymOn d (firstK (k + 1) k) *
          tensorPermutation d (k + 1) ((π0 k)⁻¹ * π * π0 k)) := by
      rw [← T_mul, ← T_mul]
      simp only [Matrix.mul_assoc]
    rw [e, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hβ, Matrix.mulVec_smul]
  | zero => exact ⟨0, by rw [Matrix.mulVec_zero, zero_smul]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [Matrix.mulVec_add, ha, hb, add_smul]⟩
  | smul c x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨c * a, by rw [Matrix.mulVec_smul, ha, smul_smul]⟩

include hk hlam in
lemma c9_ne : κY lam / (2 * (k.factorial : ℂ)) ≠ 0 := by
  rw [c9_val hk lam hlam]
  have : (((k : ℝ) + 1) / (2 * k) : ℝ) ≠ 0 := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  exact_mod_cast this

include hk hlam in
/-- on `range Π ∩ range Π⁺_{01}`: `ω = c⁻¹ Π Π⁺ Π⁻_S ω` -/
lemma omega_eq (ω : Vec (k + 1) d) (hP : isotypicProjector lam *ᵥ ω = ω)
    (hs : symPair d (0 : Fin (k + 1)) (o1 hk) *ᵥ ω = ω) :
    ω = (κY lam / (2 * (k.factorial : ℂ)))⁻¹ •
      ((isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk)) *ᵥ
        (antisymOn d (S9 k) *ᵥ ω)) := by
  have hW : (isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk)) *ᵥ ω = ω := by
    rw [← Matrix.mulVec_mulVec, hs, hP]
  have hQ2 : (isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk)) *ᵥ
      (antisymOn d (S9 k) *ᵥ ω) = (κY lam / (2 * (k.factorial : ℂ))) • ω := by
    calc (isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk)) *ᵥ
          (antisymOn d (S9 k) *ᵥ ω)
        = (isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk)) *ᵥ
          (antisymOn d (S9 k) *ᵥ
            ((isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk)) *ᵥ ω)) := by
          rw [hW]
      _ = ((isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk)) * antisymOn d (S9 k) *
          (isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk))) *ᵥ ω := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = ((κY lam / (2 * (k.factorial : ℂ))) •
          (isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk))) *ᵥ ω := by
          rw [Q_anti_Q hk lam hlam]
      _ = (κY lam / (2 * (k.factorial : ℂ))) • ω := by
          rw [Matrix.smul_mulVec, hW]
  rw [hQ2, smul_smul, inv_mul_cancel₀ (c9_ne hk lam hlam), one_smul]

include hk hlam in
lemma part8_iii (ω : Vec (k + 1) d) (hω : ω ∈ V8 k d)
    (hs : symPair d (0 : Fin (k + 1)) (o1 hk) *ᵥ ω = ω) :
    ∃ c : ℂ, ω = c • (symPair d (0 : Fin (k + 1)) (o1 hk) *ᵥ v0f k d) := by
  have hP : isotypicProjector lam *ᵥ ω = ω :=
    (mem_range_idem _ (iso_idem lam) ω).mp (V8_le_range hk lam hlam hω)
  obtain ⟨α, hα⟩ := A9_V8 hk lam hlam ω hω
  refine ⟨(κY lam / (2 * (k.factorial : ℂ)))⁻¹ * α, ?_⟩
  have hsv : (isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk)) *ᵥ v0f k d =
      symPair d (0 : Fin (k + 1)) (o1 hk) *ᵥ v0f k d := by
    rw [← sym_comm, ← Matrix.mulVec_mulVec, iso_v0 hk lam hlam]
  conv_lhs => rw [omega_eq hk lam hlam ω hP hs]
  rw [hα, Matrix.mulVec_smul, hsv, smul_smul]

include hk hlam in
lemma part8_ii : Module.finrank ℂ (V8 k d ⊓
    LinearMap.range (Matrix.mulVecLin (symPair d (0 : Fin (k + 1)) (o1 hk))) : Submodule ℂ _) = 1 := by
  have hkd := hkd6 hk lam hlam
  have heq : V8 k d ⊓ LinearMap.range (Matrix.mulVecLin (symPair d (0 : Fin (k + 1)) (o1 hk))) =
      Submodule.span ℂ {symPair d (0 : Fin (k + 1)) (o1 hk) *ᵥ v0f k d} := by
    apply le_antisymm
    · rintro ω ⟨h1, h2⟩
      have hs := (mem_range_idem _ (sym_idem (d := d) hk) ω).mp h2
      obtain ⟨c, hc⟩ := part8_iii hk lam hlam ω h1 hs
      exact Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨s_V8 hk _ v0_mem_V8, ⟨v0f k d, rfl⟩⟩
  rw [heq, finrank_span_singleton (sv0_ne hkd hk)]

end Parts8

section Final8

variable {k d : ℕ} (hk : 1 ≤ k) (lam : Partition d (k + 1))
  (hlam : lam.val.rowLens = 2 :: List.replicate (k - 1) 1)

include hk hlam in
lemma V8_irr (W : Submodule ℂ (Vec (k + 1) d)) (hW : W ≤ V8 k d)
    (hinv : ∀ π : Equiv.Perm (Fin (k + 1)), ∀ w ∈ W, P (k + 1) d π *ᵥ w ∈ W) :
    W = ⊥ ∨ W = V8 k d := by
  rcases irreducible4 lam W (le_trans hW (V8_le_span hk lam hlam)) hinv with h | h
  · exact Or.inl h
  · right
    apply le_antisymm hW
    rw [h]
    exact V8_le_span hk lam hlam

include hk hlam in
lemma V8_ne_bot : V8 k d ≠ ⊥ := by
  intro h
  have hkd := hkd6 hk lam hlam
  have := v0_mem_V8 (k := k) (d := d)
  rw [h, Submodule.mem_bot] at this
  exact v0_ne hkd hk this

lemma tensorPow_sym (M : Matrix (Fin d) (Fin d) ℂ) :
    tensorPow (ι := Fin (k + 1)) M * symPair d (0 : Fin (k + 1)) (o1 hk) =
      symPair d (0 : Fin (k + 1)) (o1 hk) * tensorPow (ι := Fin (k + 1)) M := by
  rw [← Tm_sA, tensorPow_Tm]

lemma iso_A9 : isotypicProjector lam * antisymOn d (S9 k) =
    antisymOn d (S9 k) * isotypicProjector lam := by
  rw [iso_eq, ← Tm_aS, ← Tm_cv, ← Tm_cv, EY_comm]

include hk hlam in
lemma part8_iv : LinearMap.range (Matrix.mulVecLin (isotypicProjector lam)) ⊓
    LinearMap.range (Matrix.mulVecLin (symPair d (0 : Fin (k + 1)) (o1 hk))) =
      Submodule.span ℂ (Set.range fun U : Matrix.specialUnitaryGroup (Fin d) ℂ =>
        tensorPow (ι := Fin (k + 1)) (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ
          (symPair d (0 : Fin (k + 1)) (o1 hk) *ᵥ v0f k d)) := by
  have hkd := hkd6 hk lam hlam
  have hsv : (isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk)) *ᵥ v0f k d =
      symPair d (0 : Fin (k + 1)) (o1 hk) *ᵥ v0f k d := by
    rw [← sym_comm, ← Matrix.mulVec_mulVec, iso_v0 hk lam hlam]
  apply le_antisymm
  · rintro ω ⟨h1, h2⟩
    have hP := (mem_range_idem _ (iso_idem lam) ω).mp h1
    have hs := (mem_range_idem _ (sym_idem (d := d) hk) ω).mp h2
    rw [omega_eq hk lam hlam ω hP hs]
    apply Submodule.smul_mem
    have hAω : antisymOn d (S9 k) *ᵥ ω ∈
        LinearMap.range (Matrix.mulVecLin (isotypicProjector lam)) ⊓
          LinearMap.range (Matrix.mulVecLin (antisymOn d (S9 k))) := by
      refine ⟨?_, ⟨ω, rfl⟩⟩
      show antisymOn d (S9 k) *ᵥ ω ∈ LinearMap.range (Matrix.mulVecLin (isotypicProjector lam))
      rw [mem_range_idem _ (iso_idem lam), Matrix.mulVec_mulVec, iso_A9, ← Matrix.mulVec_mulVec,
        hP]
    rw [part_i hk lam hlam (S9 k) (π0 k) (image_π0 hk)] at hAω
    have hmap := Submodule.mem_map_of_mem
      (f := Matrix.mulVecLin (isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk))) hAω
    rw [Submodule.map_span] at hmap
    refine (Submodule.span_le.mpr ?_) hmap
    rintro _ ⟨_, ⟨U, rfl⟩, rfl⟩
    show (isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk)) *ᵥ
      (tensorPow (ι := Fin (k + 1)) (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ
        (tensorPermutation d (k + 1) (π0 k) *ᵥ repState (k + 1) d lam.val)) ∈ _
    have hc : cc k / c0 lam ≠ 0 := div_ne_zero (cc_ne k) (c0_ne lam)
    have hφ' : tensorPermutation d (k + 1) (π0 k) *ᵥ repState (k + 1) d lam.val =
        (cc k / c0 lam)⁻¹ • v0f k d := by
      rw [v0_rel hk lam hlam hkd, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [hφ', Matrix.mulVec_smul, Matrix.mulVec_smul]
    apply Submodule.smul_mem
    have hcomm : (isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk)) *
        tensorPow (ι := Fin (k + 1)) (U : Matrix (Fin d) (Fin d) ℂ) =
        tensorPow (ι := Fin (k + 1)) (U : Matrix (Fin d) (Fin d) ℂ) *
          (isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk)) := by
      rw [Matrix.mul_assoc, ← tensorPow_sym hk, ← Matrix.mul_assoc, ← tensorPow_iso,
        Matrix.mul_assoc]
    rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hsv]
    exact Submodule.subset_span ⟨U, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨U, rfl⟩
    constructor
    · show _ ∈ LinearMap.range (Matrix.mulVecLin (isotypicProjector lam))
      have hPs : isotypicProjector lam *ᵥ (symPair d (0 : Fin (k + 1)) (o1 hk) *ᵥ v0f k d) =
          symPair d (0 : Fin (k + 1)) (o1 hk) *ᵥ v0f k d := by
        rw [Matrix.mulVec_mulVec, hsv]
      rw [mem_range_idem _ (iso_idem lam), Matrix.mulVec_mulVec, ← tensorPow_iso,
        ← Matrix.mulVec_mulVec, hPs]
    · show _ ∈ LinearMap.range (Matrix.mulVecLin (symPair d (0 : Fin (k + 1)) (o1 hk)))
      have hss : symPair d (0 : Fin (k + 1)) (o1 hk) *ᵥ (symPair d (0 : Fin (k + 1)) (o1 hk) *ᵥ
          v0f k d) = symPair d (0 : Fin (k + 1)) (o1 hk) *ᵥ v0f k d := by
        rw [Matrix.mulVec_mulVec, sym_idem]
      rw [mem_range_idem _ (sym_idem (d := d) hk), Matrix.mulVec_mulVec, ← tensorPow_sym hk,
        ← Matrix.mulVec_mulVec, hss]

end Final8

end

end W76

/-- **Lemma 8**, arXiv:2610.02103v1, p. 44. On `k + 1` qudits (`k ≥ 1`; `d ≥ k` follows from `λ` having `k` rows and at most `d`), with
`v₀ = |0⟩ ⊗ |Λ⟩` (`|Λ⟩ = |0 ∧ ⋯ ∧ (k − 1)⟩` on registers `1, …, k`) and
`V_{(2,1^{k−1})} = span{P_π v₀ : π ∈ S_{k+1}}`:
(i) `V` carries the `S_{k+1}` irrep `(2, 1^{k−1})`: it lies in the `(2, 1^{k−1})`-isotypic component
and is an irreducible `S_{k+1}`-module;
(ii) the subspace of `V` in which qudits `0, 1` are symmetric is one-dimensional;
(iii) every `|ω⟩ ∈ V` with `((I + P_{(0,1)})/2)|ω⟩ = |ω⟩` is a multiple of `((I + P_{(0,1)})/2) v₀`;
(iv) (closing note) `(I + P_{(0,1)})/2` acts as a rank-one projection on the multiplicity space
`P_{(2,1^{k−1})}`: within the isotypic component its range is
`span{U^{⊗(k+1)} ((I + P_{(0,1)})/2) v₀ : U ∈ SU(d)}` (`= Q^d ⊗ span{|β⟩}`). -/
theorem solution {k d : ℕ} (hk : 1 ≤ k) (lam : Partition d (k + 1))
    (hlam : lam.val.rowLens = 2 :: List.replicate (k - 1) 1) :
    let v0 : Vec (k + 1) d := fun x => if (x 0 : ℕ) = 0 then wedgeVec k d (fun i => x i.succ) else 0
    let r0 : Fin (k + 1) := 0
    let r1 : Fin (k + 1) := ⟨1, by omega⟩
    let V : Submodule ℂ (Vec (k + 1) d) :=
      Submodule.span ℂ (Set.range fun π : Equiv.Perm (Fin (k + 1)) => P (k + 1) d π *ᵥ v0)
    (V ≤ LinearMap.range (Matrix.mulVecLin (isotypicProjector lam)) ∧ V ≠ ⊥ ∧
      ∀ W : Submodule ℂ (Vec (k + 1) d), W ≤ V →
        (∀ π : Equiv.Perm (Fin (k + 1)), ∀ w ∈ W, P (k + 1) d π *ᵥ w ∈ W) → W = ⊥ ∨ W = V) ∧
    Module.finrank ℂ (V ⊓ LinearMap.range (Matrix.mulVecLin (symPair d r0 r1)) : Submodule ℂ _) = 1 ∧
    (∀ ω ∈ V, symPair d r0 r1 *ᵥ ω = ω → ∃ c : ℂ, ω = c • (symPair d r0 r1 *ᵥ v0)) ∧
    LinearMap.range (Matrix.mulVecLin (isotypicProjector lam)) ⊓
        LinearMap.range (Matrix.mulVecLin (symPair d r0 r1)) =
      Submodule.span ℂ (Set.range fun U : Matrix.specialUnitaryGroup (Fin d) ℂ =>
        tensorPow (ι := Fin (k + 1)) (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ (symPair d r0 r1 *ᵥ v0)) := by
  intro v0 r0 r1 V
  exact ⟨⟨W76.V8_le_range hk lam hlam, W76.V8_ne_bot hk lam hlam,
    fun W hW hinv => W76.V8_irr hk lam hlam W hW hinv⟩, W76.part8_ii hk lam hlam,
    fun ω hω hs => W76.part8_iii hk lam hlam ω hω hs, W76.part8_iv hk lam hlam⟩
