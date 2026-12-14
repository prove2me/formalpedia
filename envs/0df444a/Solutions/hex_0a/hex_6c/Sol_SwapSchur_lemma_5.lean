-- Prove2me | solution 1 for SwapSchur.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:38:43.806679+00:00
-- url     : https://prove2.me/submissions/ee7b427f-b767-408c-a034-36dc5003bb19

import Mathlib
import Definitions.hex_e2.hex_86.Def_SwapSchur_Basic

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

open SwapSchur QAlgorithms.Schur

namespace P2M_0a6c47a5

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

section Embed

variable {d : ℕ}

/-- splitting a configuration into its parts on `M` and on the complement -/
def eM {N : ℕ} (M : Finset (Fin N)) (d : ℕ) :
    (Fin N → Fin d) ≃ ({i // i ∈ M} → Fin d) × ({i // i ∉ M} → Fin d) :=
  Equiv.piEquivPiSubtypeProd (fun i => i ∈ M) (fun _ => Fin d)

lemma embedOn_eq {N : ℕ} (M : Finset (Fin N)) (A : GOp {i // i ∈ M} d) :
    embedOn M A = (A ⊗ₖ (1 : Matrix ({i // i ∉ M} → Fin d) ({i // i ∉ M} → Fin d) ℂ)).submatrix
      (eM M d) (eM M d) := by
  ext y x
  simp only [embedOn, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, eM,
    Equiv.piEquivPiSubtypeProd_apply, Matrix.one_apply]
  have key : (∀ i, i ∉ M → y i = x i) ↔
      ((fun i : {i // i ∉ M} => y i.1) = fun i : {i // i ∉ M} => x i.1) := by
    constructor
    · intro h; funext i; exact h i.1 i.2
    · intro h i hi; exact congrFun h ⟨i, hi⟩
  by_cases hyx : ∀ i, i ∉ M → y i = x i
  · rw [if_pos hyx, if_pos (key.mp hyx), mul_one]
  · rw [if_neg hyx, if_neg (fun h => hyx (key.mpr h)), mul_zero]

lemma embedOn_mul {N : ℕ} (M : Finset (Fin N)) (A B : GOp {i // i ∈ M} d) :
    embedOn M (A * B) = embedOn M A * embedOn M B := by
  simp only [embedOn_eq]
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

lemma embedOn_herm {N : ℕ} (M : Finset (Fin N)) (A : GOp {i // i ∈ M} d) :
    (embedOn M A)ᴴ = embedOn M Aᴴ := by
  simp only [embedOn_eq]
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

lemma embedOn_sum {N : ℕ} (M : Finset (Fin N)) {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (A : ι → GOp {i // i ∈ M} d) :
    embedOn M (∑ i ∈ s, c i • A i) = ∑ i ∈ s, c i • embedOn M (A i) := by
  ext y x
  simp only [embedOn, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : ∀ i, i ∉ M → y i = x i
  · simp only [if_pos h]
  · simp only [if_neg h, mul_zero, Finset.sum_const_zero]

lemma onSubset_mul {N : ℕ} (M : Finset (Fin N)) (A B : Op M.card d) :
    onSubset M (A * B) = onSubset M A * onSubset M B := by
  simp only [onSubset, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

lemma onSubset_herm {N : ℕ} (M : Finset (Fin N)) (A : Op M.card d) :
    onSubset M Aᴴ = (onSubset M A)ᴴ := by
  simp only [onSubset, Matrix.reindex_apply, Matrix.conjTranspose_submatrix]

lemma onSubset_sum {N : ℕ} (M : Finset (Fin N)) {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (A : ι → Op M.card d) :
    onSubset M (∑ i ∈ s, c i • A i) = ∑ i ∈ s, c i • onSubset M (A i) := by
  ext a b
  simp [onSubset, Matrix.reindex_apply, Matrix.sum_apply]

lemma embed_T {N : ℕ} (M : Finset (Fin N)) (σ : Equiv.Perm (Fin M.card)) :
    embedOn M (onSubset M (tensorPermutation d M.card σ)) =
      tensorPermutation d N (σ.extendDomain (M.orderIsoOfFin rfl).toEquiv) := by
  set f := (M.orderIsoOfFin rfl).toEquiv with hf
  have hc : ∀ a : {i // i ∈ M} → Fin d, (cfgEquiv d M).symm a = fun k => a (f k) :=
    fun a => rfl
  have hinv : ∀ i, (σ.extendDomain f).symm i = (σ⁻¹.extendDomain f) i := by
    intro i; rw [← Equiv.Perm.extendDomain_inv]; rfl
  ext y x
  have key : ((∀ i, i ∉ M → y i = x i) ∧
      ((fun k => y (f k).1) = (fun k => x (f k).1) ∘ σ.symm)) ↔
      (y = x ∘ (σ.extendDomain f).symm) := by
    constructor
    · rintro ⟨h1, h2⟩
      funext i
      simp only [Function.comp_apply, hinv]
      by_cases hi : i ∈ M
      · rw [Equiv.Perm.extendDomain_apply_subtype _ _ hi]
        have := congrFun h2 (f.symm ⟨i, hi⟩)
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
        exact this
      · rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ hi]
        exact h1 i hi
    · intro h
      subst h
      constructor
      · intro i hi
        simp only [Function.comp_apply, hinv, Equiv.Perm.extendDomain_apply_not_subtype _ _ hi]
      · funext k
        simp only [Function.comp_apply, hinv, Equiv.Perm.extendDomain_apply_image]
        try rfl
  simp only [embedOn, onSubset, tensorPermutation, Matrix.of_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, hc]
  by_cases hA : ∀ i, i ∉ M → y i = x i
  · rw [if_pos hA]
    by_cases hB : (fun k => y (f k).1) = (fun k => x (f k).1) ∘ σ.symm
    · rw [if_pos hB, if_pos (key.mp ⟨hA, hB⟩)]
    · rw [if_neg hB, if_neg (fun hC => hB (key.mpr hC).2)]
  · rw [if_neg hA, if_neg (fun hC => hA (key.mpr hC).1)]

end Embed

end

end P2M_0a6c47a5

open P2M_0a6c47a5 in
theorem solution {N d : ℕ} (M : Finset (Fin N)) (lam : Partition d N) (mu : Partition d M.card) :
    let Q : Op N d := embedOn M (isoProjOn M mu)
    Q * isotypicProjector lam = isotypicProjector lam * Q ∧
    (Q * isotypicProjector lam) * (Q * isotypicProjector lam) = Q * isotypicProjector lam ∧
    (Q * isotypicProjector lam)ᴴ = Q * isotypicProjector lam := by
  intro Q
  have hcomm : Q * isotypicProjector lam = isotypicProjector lam * Q := by
    simp only [Q, isoProjOn]
    rw [iso_eq mu, Tm, onSubset_sum, embedOn_sum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [embed_T, smul_mul_assoc, mul_smul_comm, iso_comm]
  have hQQ : Q * Q = Q := by
    simp only [Q, isoProjOn]
    rw [← embedOn_mul, ← onSubset_mul, iso_idem]
  have hQH : Qᴴ = Q := by
    simp only [Q, isoProjOn]
    rw [embedOn_herm, ← onSubset_herm, iso_herm]
  have hPP := iso_idem lam
  have hPH := iso_herm lam
  refine ⟨hcomm, ?_, ?_⟩
  · calc Q * isotypicProjector lam * (Q * isotypicProjector lam)
        = Q * (isotypicProjector lam * Q) * isotypicProjector lam := by
          simp only [Matrix.mul_assoc]
      _ = Q * (Q * isotypicProjector lam) * isotypicProjector lam := by rw [hcomm]
      _ = (Q * Q) * (isotypicProjector lam * isotypicProjector lam) := by
          simp only [Matrix.mul_assoc]
      _ = Q * isotypicProjector lam := by rw [hQQ, hPP]
  · rw [Matrix.conjTranspose_mul, hPH, hQH, hcomm]


