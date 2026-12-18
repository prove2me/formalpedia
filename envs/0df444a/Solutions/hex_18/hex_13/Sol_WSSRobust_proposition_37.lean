-- Prove2me | solution 1 for WSSRobust.proposition_37
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T12:29:34.402576+00:00
-- url     : https://prove2.me/submissions/d4a9742c-a2eb-49ed-a30e-536db3ea6e31

import Mathlib
import Definitions.hex_85.hex_21.Def_WSSRobust_Estimation

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

open QAlgorithms QAlgorithms.Schur

namespace W107P37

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

end

noncomputable section

section PartB

variable {d n : ℕ}

lemma sum_cv (x y : Equiv.Perm (Fin n) → ℂ) :
    ∑ z, cv x y z = (∑ z, x z) * (∑ z, y z) := by
  simp only [cv]
  rw [Finset.sum_comm, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft w⁻¹) y

lemma sum_bY (lam : Partition d n) :
    ∑ z, bY lam z = ∑ z ∈ columnPermutations lam, sg z := by
  unfold bY
  rw [← Finset.sum_filter]
  congr 1
  ext z
  simp

lemma sum_aY (lam : Partition d n) :
    ∑ z, aY lam z = ((rowPermutations lam).card : ℂ) := by
  unfold aY
  rw [← Finset.sum_filter]
  simp

lemma sum_sg_C_eq_zero (lam : Partition d n) {i j : Fin n} (hij : i ≠ j)
    (h : cl lam i = cl lam j) :
    ∑ z ∈ columnPermutations lam, sg z = 0 := by
  have hτ : Equiv.swap i j ∈ columnPermutations lam := swap_mem_C lam h
  have hS : ∑ z ∈ columnPermutations lam, sg z =
      ∑ z ∈ columnPermutations lam, sg (Equiv.swap i j * z) := by
    refine Finset.sum_nbij' (fun z => Equiv.swap i j * z) (fun z => Equiv.swap i j * z)
      ?_ ?_ ?_ ?_ ?_
    · intro z hz; exact C_mul lam hτ hz
    · intro z hz; exact C_mul lam hτ hz
    · intro z _; simp [← mul_assoc]
    · intro z _; simp [← mul_assoc]
    · intro z _; simp [← mul_assoc]
  have hneg : ∀ z : Equiv.Perm (Fin n), sg (Equiv.swap i j * z) = - sg z := by
    intro z
    rw [sg_mul]
    simp [sg, Equiv.Perm.sign_swap hij]
  simp only [hneg, Finset.sum_neg_distrib] at hS
  have : (2 : ℂ) * ∑ z ∈ columnPermutations lam, sg z = 0 := by
    rw [two_mul]; nth_rewrite 2 [hS]; ring
  simpa using this

lemma sum_EY (lam : Partition d n) :
    ∑ π, EY lam π =
      fY lam 1 * ((Fintype.card (Equiv.Perm (Fin n)) : ℂ) * ∑ σ, fY lam σ) := by
  simp only [EY]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  have hh : ∀ h : Equiv.Perm (Fin n), ∑ π, fY lam (h⁻¹ * π * h) = ∑ σ, fY lam σ := by
    intro h
    exact Equiv.sum_comp ((Equiv.mulLeft h⁻¹).trans (Equiv.mulRight h)) (fY lam)
  rw [Finset.sum_congr rfl (fun h _ => hh h), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma sum_fY (lam : Partition d n) :
    ∑ σ, fY lam σ = (κY lam)⁻¹ * ((∑ z, aY lam z) * (∑ z, bY lam z)) := by
  simp only [fY, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum]
  congr 1
  exact sum_cv _ _

/-- all cells lie in row `0` when the first row has `n` boxes -/
lemma cells_row0 (lam : Partition d n) (h : lam.val.rowLen 0 = n) :
    ∀ c ∈ lam.val.cells, c.1 = 0 := by
  have hc : (lam.val.row 0).card = lam.val.cells.card := by
    rw [← YoungDiagram.rowLen_eq_card, h]
    exact lam.property.1.symm
  have := Finset.filter_card_eq (p := fun c : ℕ × ℕ => c.fst = 0) (s := lam.val.cells) hc
  exact this

lemma exists_cell_10 (lam : Partition d n) (h : lam.val.rowLen 0 ≠ n) :
    (1, 0) ∈ lam.val := by
  by_contra h10
  apply h
  have hall : ∀ c ∈ lam.val.cells, c.1 = 0 := by
    intro c hc
    by_contra hne
    apply h10
    exact lam.val.up_left_mem (Nat.one_le_iff_ne_zero.mpr hne) (Nat.zero_le _) hc
  rw [YoungDiagram.rowLen_eq_card]
  have : lam.val.row 0 = lam.val.cells := by
    unfold YoungDiagram.row
    exact Finset.filter_true_of_mem hall
  rw [this]
  exact lam.property.1

lemma R_univ (lam : Partition d n) (h : lam.val.rowLen 0 = n) (π : Equiv.Perm (Fin n)) :
    π ∈ rowPermutations lam := by
  rw [mem_R]
  intro i
  simp only [rw']
  rw [cells_row0 lam h _ ((cellNumbering lam).symm (π i)).2,
    cells_row0 lam h _ ((cellNumbering lam).symm i).2]

lemma C_one (lam : Partition d n) (h : lam.val.rowLen 0 = n) :
    columnPermutations lam = {1} := by
  ext π
  simp only [Finset.mem_singleton]
  constructor
  · intro hπ
    exact R_inter_C lam (R_univ lam h π) hπ
  · rintro rfl
    exact one_mem_C lam

lemma sum_EY_row (lam : Partition d n) (h : lam.val.rowLen 0 = n) : ∑ π, EY lam π = 1 := by
  have hb : ∑ z, bY lam z = 1 := by
    rw [sum_bY, C_one lam h, Finset.sum_singleton]
    simp [sg]
  have haY : ∀ z, aY lam z = 1 := fun z => by simp [aY, R_univ lam h z]
  have hbY : ∀ z, bY lam z = if z = 1 then 1 else 0 := by
    intro z
    simp only [bY, C_one lam h, Finset.mem_singleton]
    split_ifs with hz
    · subst hz; simp [sg]
    · rfl
  have heY : ∀ z, eY lam z = 1 := by
    intro z
    simp only [eY, cv, haY, one_mul, hbY, inv_mul_eq_one]
    simp
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hκ : κY lam = (Fintype.card (Equiv.Perm (Fin n)) : ℂ) := by
    have h1 := congrFun (eY_sq' lam) 1
    simp only [cv, heY, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Pi.smul_apply, smul_eq_mul] at h1
    exact h1.symm
  rw [sum_EY, sum_fY, hb, fY_one, hκ, sum_aY]
  have hR : rowPermutations lam = Finset.univ := by
    ext π; simp [R_univ lam h π]
  rw [hR, Finset.card_univ]
  field_simp

lemma sum_EY_notrow (lam : Partition d n) (h : lam.val.rowLen 0 ≠ n) : ∑ π, EY lam π = 0 := by
  have h10 := exists_cell_10 lam h
  have h00 : (0, 0) ∈ lam.val := lam.val.up_left_mem (Nat.zero_le 1) le_rfl h10
  set i := cellNumbering lam ⟨(0, 0), h00⟩ with hi
  set j := cellNumbering lam ⟨(1, 0), h10⟩ with hj
  have hij : i ≠ j := by
    intro hh
    have := (cellNumbering lam).injective hh
    simp at this
  have hcl : cl lam i = cl lam j := by
    simp [cl, hi, hj]
  have hb : ∑ z, bY lam z = 0 := by
    rw [sum_bY]; exact sum_sg_C_eq_zero lam hij hcl
  rw [sum_EY, sum_fY, hb]
  ring

end PartB

end

noncomputable section

section PartA

variable {d n : ℕ}

lemma T_mul_pk (π : Equiv.Perm (Fin n)) (v : EuclideanSpace ℂ (Fin d)) :
    tensorPermutation d n π * piKron n (pureDensity v) = piKron n (pureDensity v) := by
  ext x y
  simp only [tensorPermutation, Matrix.mul_apply, Matrix.of_apply, piKron, pureDensity]
  rw [Finset.sum_eq_single (x ∘ π)]
  · rw [if_pos (by funext i; simp), one_mul, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    congr 1
    exact Equiv.prod_comp π (fun i => v (x i))
  · intro b _ hb
    rw [if_neg, zero_mul]
    intro h; apply hb; rw [h]; funext i; simp
  · simp

lemma Tm_mul_pk (c : Equiv.Perm (Fin n) → ℂ) (v : EuclideanSpace ℂ (Fin d)) :
    Tm d c * piKron n (pureDensity v) = (∑ π, c π) • piKron n (pureDensity v) := by
  simp only [Tm, Finset.sum_mul, Matrix.smul_mul, T_mul_pk, Finset.sum_smul]

lemma trace_piKron (A : Matrix (Fin d) (Fin d) ℂ) : (piKron n A).trace = A.trace ^ n := by
  simp only [Matrix.trace, Matrix.diag, piKron, Matrix.of_apply]
  rw [show (∑ x : Fin n → Fin d, ∏ i, A (x i) (x i)) = ∏ _i : Fin n, ∑ j, A j j from
    (Fintype.prod_sum (fun (_ : Fin n) (j : Fin d) => A j j)).symm]
  simp

lemma trace_pd (v : EuclideanSpace ℂ (Fin d)) (hv : ‖v‖ = 1) : (pureDensity v).trace = 1 := by
  have hs : ∑ i, ‖v i‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_eq v
    rw [hv] at h
    have h2 : (0:ℝ) ≤ ∑ i, ‖v i‖ ^ 2 := Finset.sum_nonneg (fun i _ => by positivity)
    have h3 := congrArg (· ^ 2) h
    simp only [one_pow] at h3
    rw [Real.sq_sqrt h2] at h3
    exact h3.symm
  simp only [Matrix.trace, Matrix.diag, pureDensity, Matrix.of_apply, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  exact_mod_cast hs

lemma outcomeProb_pk (v : EuclideanSpace ℂ (Fin d)) (hv : ‖v‖ = 1) (lam : Partition d n) :
    WSSRobust.outcomeProb (piKron n (pureDensity v)) lam =
      if lam.val.rowLen 0 = n then 1 else 0 := by
  have h1 : WSSRobust.outcomeProb (piKron n (pureDensity v)) lam = (∑ π, EY lam π).re := by
    simp only [WSSRobust.outcomeProb, effectProb]
    rw [iso_eq, Tm_mul_pk, Matrix.trace_smul, trace_piKron, trace_pd v hv, one_pow,
      smul_eq_mul, mul_one]
  rw [h1]
  split_ifs with h
  · rw [sum_EY_row lam h]; simp
  · rw [sum_EY_notrow lam h]; simp

lemma effectProb_sum (M : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (p : Fin d → ℝ)
    (X : Fin d → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    effectProb M (∑ k, (p k : ℂ) • X k) = ∑ k, p k * effectProb M (X k) := by
  simp only [effectProb, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul]

lemma outcomeProb_eigenMixture (p : Fin d → ℝ) (hp : ∑ k, p k = 1)
    (v : Fin d → EuclideanSpace ℂ (Fin d)) (hv : ∀ k, ‖v k‖ = 1) (lam : Partition d n) :
    WSSRobust.outcomeProb (WSSRobust.eigenMixture n p v) lam =
      if lam.val.rowLen 0 = n then 1 else 0 := by
  unfold WSSRobust.outcomeProb WSSRobust.eigenMixture
  rw [effectProb_sum]
  have : ∀ k, effectProb (isotypicProjector lam) (piKron n (pureDensity (v k))) =
      if lam.val.rowLen 0 = n then 1 else 0 := fun k => outcomeProb_pk (v k) (hv k) lam
  simp only [this]
  rw [← Finset.sum_mul, hp, one_mul]

lemma marginal_piKron (i : Fin n) (A : Matrix (Fin d) (Fin d) ℂ) :
    WSSRobust.marginal i (piKron n A) =
      A.trace ^ (Fintype.card {j : Fin n // j ≠ i}) • A := by
  ext a b
  simp only [WSSRobust.marginal, piKron, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hsplit : ∀ y : {j : Fin n // j ≠ i} → Fin d,
      ∏ j, A (WSSRobust.splitAt i a y j) (WSSRobust.splitAt i b y j) =
        A a b * ∏ j : {j : Fin n // j ≠ i}, A (y j) (y j) := by
    intro y
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
    congr 1
    · simp [WSSRobust.splitAt]
    · refine Finset.prod_congr rfl (fun j _ => ?_)
      simp [WSSRobust.splitAt, j.2]
  simp only [hsplit]
  rw [← Finset.mul_sum, mul_comm]
  congr 1
  rw [show (∑ y : {j : Fin n // j ≠ i} → Fin d, ∏ j, A (y j) (y j)) =
      ∏ _j : {j : Fin n // j ≠ i}, ∑ c, A c c from
    (Fintype.prod_sum (fun (_ : {j : Fin n // j ≠ i}) (c : Fin d) => A c c)).symm]
  simp [Matrix.trace]

lemma marginal_pk (i : Fin n) (v : EuclideanSpace ℂ (Fin d)) (hv : ‖v‖ = 1) :
    WSSRobust.marginal i (piKron n (pureDensity v)) = pureDensity v := by
  rw [marginal_piKron, trace_pd v hv, one_pow, one_smul]

lemma marginal_eigenMixture (i : Fin n) (p : Fin d → ℝ) (v : Fin d → EuclideanSpace ℂ (Fin d))
    (hv : ∀ k, ‖v k‖ = 1) :
    WSSRobust.marginal i (WSSRobust.eigenMixture n p v) = ∑ k, (p k : ℂ) • pureDensity (v k) := by
  have hlin : ∀ (c : Fin d → ℂ) (X : Fin d → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ),
      WSSRobust.marginal i (∑ k, c k • X k) = ∑ k, c k • WSSRobust.marginal i (X k) := by
    intro c X
    ext a b
    simp only [WSSRobust.marginal, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  unfold WSSRobust.eigenMixture
  rw [hlin]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [marginal_pk i (v k) (hv k)]

lemma pd_psd (v : EuclideanSpace ℂ (Fin d)) : (pureDensity v).PosSemidef := by
  have : pureDensity v = (Matrix.of fun (_ : Unit) (b : Fin d) => star (v b))ᴴ *
      (Matrix.of fun (_ : Unit) (b : Fin d) => star (v b)) := by
    ext a b
    simp [pureDensity, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [this]
  exact Matrix.posSemidef_conjTranspose_mul_self _

open scoped MatrixOrder in
lemma piKron_psd (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.PosSemidef) :
    (piKron n A).PosSemidef := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have hk : piKron n A = (piKron n B)ᴴ * piKron n B := by
    ext x y
    simp only [piKron, hB, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [star_prod, ← Finset.prod_mul_distrib]
  rw [hk]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma pk_density (v : EuclideanSpace ℂ (Fin d)) (hv : ‖v‖ = 1) :
    IsDensityMatrix (piKron n (pureDensity v)) :=
  ⟨piKron_psd _ (pd_psd v), by rw [trace_piKron, trace_pd v hv, one_pow]⟩

lemma eigenMixture_density (p : Fin d → ℝ) (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1)
    (v : Fin d → EuclideanSpace ℂ (Fin d)) (hv : ∀ k, ‖v k‖ = 1) :
    IsDensityMatrix (WSSRobust.eigenMixture n p v) := by
  refine ⟨?_, ?_⟩
  · unfold WSSRobust.eigenMixture
    apply Matrix.posSemidef_sum
    intro k _
    exact (piKron_psd _ (pd_psd (v k))).smul (Complex.zero_le_real.mpr (hp0 k))
  · unfold WSSRobust.eigenMixture
    rw [Matrix.trace_sum]
    simp only [Matrix.trace_smul, trace_piKron, trace_pd _ (hv _), one_pow, smul_eq_mul, mul_one]
    exact_mod_cast hp1

lemma traceDist_self' (ρ : Matrix (Fin d) (Fin d) ℂ) : WSSRobust.traceDist ρ ρ = 0 := by
  simp [WSSRobust.traceDist, traceNorm]

lemma spec_mem (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensityMatrix ρ)
    (v : Fin d → EuclideanSpace ℂ (Fin d)) (hv : WSSRobust.IsSortedEigenbasis ρ v) :
    WSSRobust.spec ρ ∈ KWSpectrum.Estimator.SpectrumSet d := by
  by_cases h : ∃ r, KWSpectrum.Estimator.IsSpectrumOf ρ r
  · have e : WSSRobust.spec ρ = h.choose := by
      unfold WSSRobust.spec; rw [dif_pos h]
    rw [e]; exact h.choose_spec.1
  · exfalso
    have h0 : WSSRobust.spec ρ = 0 := by
      unfold WSSRobust.spec; rw [dif_neg h]
    have h1 := hv.2
    rw [h0] at h1
    simp only [Pi.zero_apply, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero] at h1
    have htr := hρ.2
    rw [h1, Matrix.trace_zero] at htr
    exact zero_ne_one htr

end PartA

end

noncomputable section

section PartB3

variable {d n : ℕ}

lemma tv_single [NeZero d] (p : Fin d → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    WSSRobust.tvDist (Pi.single 0 1) p = 1 - p 0 := by
  unfold WSSRobust.tvDist
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d))]
  have h1 : ∑ i ∈ Finset.univ.erase (0 : Fin d), |(Pi.single (0 : Fin d) (1 : ℝ) : Fin d → ℝ) i - p i|
      = ∑ i ∈ Finset.univ.erase (0 : Fin d), p i := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), zero_sub, abs_neg, abs_of_nonneg (hp0 i)]
  have h2 : ∑ i ∈ Finset.univ.erase (0 : Fin d), p i = 1 - p 0 := by
    rw [← hp1, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d))]; ring
  have hp0le : p 0 ≤ 1 := by
    rw [← hp1]; exact Finset.single_le_sum (fun i _ => hp0 i) (Finset.mem_univ 0)
  rw [h1, h2, Pi.single_eq_same, abs_of_nonneg (by linarith)]
  ring

lemma tv_single' [NeZero d] (p : Fin d → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    WSSRobust.tvDist p (Pi.single 0 1) = 1 - p 0 := by
  rw [← tv_single p hp0 hp1]
  unfold WSSRobust.tvDist
  congr 1
  refine Finset.sum_congr rfl (fun i _ => abs_sub_comm _ _)

lemma estimate_row [NeZero d] (lam : Partition d n) (hn : 1 ≤ n) (h : lam.val.rowLen 0 = n) :
    WSSRobust.estimate lam = Pi.single 0 1 := by
  funext i
  simp only [WSSRobust.estimate, KWSpectrum.Estimator.youngFrac]
  by_cases hi : i = 0
  · subst hi
    rw [Pi.single_eq_same]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp [h, hn']
  · rw [Pi.single_eq_of_ne hi]
    have : lam.val.rowLen i.val = 0 := by
      by_contra hne
      have hmem : (i.val, 0) ∈ lam.val :=
        YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
      have h0 := cells_row0 lam h _ hmem
      apply hi
      ext
      simpa using h0
    rw [this]; simp

/-- the one-row diagram with `n` boxes -/
def rowDiagram (n : ℕ) : YoungDiagram where
  cells := (Finset.range n).image (fun j => (0, j))
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at ha ⊢
    obtain ⟨j, hj, rfl⟩ := ha
    refine ⟨b.2, lt_of_le_of_lt hba.2 hj, ?_⟩
    have hb1 : b.1 = 0 := Nat.le_zero.mp hba.1
    ext
    · exact hb1.symm
    · rfl

lemma mem_rowDiagram (n : ℕ) (c : ℕ × ℕ) : c ∈ rowDiagram n ↔ c.1 = 0 ∧ c.2 < n := by
  change c ∈ (Finset.range n).image (fun j => (0, j)) ↔ _
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨rfl, hj⟩
  · rintro ⟨h1, h2⟩; exact ⟨c.2, h2, by ext <;> simp [h1]⟩

lemma rowDiagram_card (n : ℕ) : (rowDiagram n).card = n := by
  change ((Finset.range n).image (fun j => (0, j))).card = n
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_range]

lemma rowDiagram_rowLen (n : ℕ) : (rowDiagram n).rowLen 0 = n := by
  apply le_antisymm
  · by_contra hlt
    push_neg at hlt
    have : (0, n) ∈ rowDiagram n := YoungDiagram.mem_iff_lt_rowLen.mpr hlt
    rw [mem_rowDiagram] at this
    exact lt_irrefl _ this.2
  · by_contra hlt
    push_neg at hlt
    have : (0, (rowDiagram n).rowLen 0) ∈ rowDiagram n := by
      rw [mem_rowDiagram]; exact ⟨rfl, hlt⟩
    rw [YoungDiagram.mem_iff_lt_rowLen] at this
    exact lt_irrefl _ this

lemma rowDiagram_colLen [NeZero d] (n : ℕ) : (rowDiagram n).colLen 0 ≤ d := by
  have h1 : (rowDiagram n).colLen 0 ≤ 1 := by
    by_contra hlt
    push_neg at hlt
    have : (1, 0) ∈ rowDiagram n := YoungDiagram.mem_iff_lt_colLen.mpr hlt
    rw [mem_rowDiagram] at this
    exact one_ne_zero this.1
  have : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  omega

/-- the one-row partition -/
def rowPart [NeZero d] (n : ℕ) : Partition d n :=
  ⟨rowDiagram n, rowDiagram_card n, rowDiagram_colLen n⟩

lemma eq_rowPart [NeZero d] (lam : Partition d n) (h : lam.val.rowLen 0 = n) :
    lam = rowPart n := by
  apply Subtype.ext
  apply YoungDiagram.ext
  ext c
  change c ∈ lam.val ↔ c ∈ rowDiagram n
  rw [mem_rowDiagram]
  constructor
  · intro hc
    have h0 := cells_row0 lam h c hc
    refine ⟨h0, ?_⟩
    have : (0, c.2) ∈ lam.val := by
      have hc' : (c.1, c.2) ∈ lam.val := hc
      rwa [h0] at hc'
    rw [YoungDiagram.mem_iff_lt_rowLen, h] at this
    exact this
  · rintro ⟨h1, h2⟩
    have : (0, c.2) ∈ lam.val := by
      rw [YoungDiagram.mem_iff_lt_rowLen, h]; exact h2
    have hc : c = (0, c.2) := by ext <;> simp [h1]
    rw [hc]; exact this

lemma expMeas_eigenMixture [NeZero d] (hn : 1 ≤ n) (p : Fin d → ℝ) (hp0 : ∀ k, 0 ≤ p k)
    (hp1 : ∑ k, p k = 1) (v : Fin d → EuclideanSpace ℂ (Fin d)) (hv : ∀ k, ‖v k‖ = 1) :
    WSSRobust.expMeas (WSSRobust.eigenMixture n p v) (WSSRobust.loss p) = 1 - p 0 := by
  unfold WSSRobust.expMeas
  simp only [outcomeProb_eigenMixture p hp1 v hv]
  rw [Finset.sum_eq_single (rowPart n)]
  · have hr : (rowPart (d := d) n).val.rowLen 0 = n := rowDiagram_rowLen n
    rw [if_pos hr, mul_one]
    unfold WSSRobust.loss
    rw [estimate_row _ hn hr, tv_single p hp0 hp1]
  · intro lam _ hne
    rw [if_neg, mul_zero]
    intro hr
    exact hne (eq_rowPart lam hr)
  · intro h; exact absurd (Finset.mem_univ _) h

end PartB3

end

noncomputable section

section PartC

variable {d n : ℕ}

lemma pd_sq (v : EuclideanSpace ℂ (Fin d)) (hv : ‖v‖ = 1) :
    pureDensity v * pureDensity v = pureDensity v := by
  have htr := trace_pd v hv
  simp only [Matrix.trace, Matrix.diag, pureDensity, Matrix.of_apply] at htr
  ext a b
  simp only [Matrix.mul_apply, pureDensity, Matrix.of_apply]
  have : ∑ c, v a * (starRingEnd ℂ) (v c) * (v c * (starRingEnd ℂ) (v b)) =
      v a * (starRingEnd ℂ) (v b) * ∑ c, v c * (starRingEnd ℂ) (v c) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun c _ => by ring)
  rw [this, htr, mul_one]

lemma fin_zero_le [NeZero d] (j : Fin d) : (0 : Fin d) ≤ j := by
  rw [Fin.le_iff_val_le_val]; simp

lemma single_mem_spectrumSet [NeZero d] :
    (Pi.single 0 1 : Fin d → ℝ) ∈ KWSpectrum.Estimator.SpectrumSet d := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    by_cases hj : j = 0
    · subst hj
      have hi : i = 0 := le_antisymm hij (fin_zero_le i)
      subst hi; exact le_rfl
    · by_cases hi : i = 0
      · subst hi; simp [Pi.single_apply, hj]
      · simp [Pi.single_apply, hj, hi]
  · intro j
    by_cases hj : j = 0
    · subst hj; simp
    · simp [Pi.single_apply, hj]
  · simp

lemma spectrum_pure_exists [NeZero d] (v : Fin d → EuclideanSpace ℂ (Fin d))
    (hv : Orthonormal ℂ v) :
    KWSpectrum.Estimator.IsSpectrumOf (pureDensity (v 0)) (Pi.single 0 1) := by
  refine ⟨single_mem_spectrumSet, Matrix.of fun a k => v k a, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    ext k l
    have h := orthonormal_iff_ite.mp hv k l
    rw [PiLp.inner_apply] at h
    simp only [RCLike.inner_apply'] at h
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
    rw [← h]
    rfl
  · ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.star_apply, Matrix.of_apply, pureDensity]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · simp

lemma spectrum_pure_unique [NeZero d] (v : EuclideanSpace ℂ (Fin d)) (hv : ‖v‖ = 1)
    (r : Fin d → ℝ) (h : KWSpectrum.Estimator.IsSpectrumOf (pureDensity v) r) :
    r = Pi.single 0 1 := by
  obtain ⟨⟨hanti, hnn, hsum⟩, U, hU, hP⟩ := h
  have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  set D := Matrix.diagonal (fun j => (r j : ℂ)) with hD
  have hsq := pd_sq v hv
  rw [hP] at hsq
  have hDD : D * D = D := by
    have h1 : star U * (U * D * star U * (U * D * star U)) * U =
        star U * (U * D * star U) * U := by rw [hsq]
    have e1 : star U * (U * D * star U * (U * D * star U)) * U =
        (star U * U) * D * (star U * U) * D * (star U * U) := by
      simp only [Matrix.mul_assoc]
    have e2 : star U * (U * D * star U) * U = (star U * U) * D * (star U * U) := by
      simp only [Matrix.mul_assoc]
    rw [e1, e2, hUU] at h1
    simpa using h1
  have hr2 : ∀ j, r j * r j = r j := by
    intro j
    have := congrFun (congrFun hDD j) j
    simp only [hD, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at this
    exact_mod_cast this
  have h01 : ∀ j, r j = 0 ∨ r j = 1 := by
    intro j
    have h2 := hr2 j
    have h3 : r j * (r j - 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp h3 with h | h
    · left; exact h
    · right; linarith
  have hr0 : r 0 = 1 := by
    rcases h01 0 with h0 | h0
    · exfalso
      have hall : ∀ j, r j = 0 := fun j =>
        le_antisymm (by have := hanti (fin_zero_le j); rw [h0] at this; exact this) (hnn j)
      have hz : ∑ j, r j = 0 := Finset.sum_eq_zero (fun j _ => hall j)
      rw [hsum] at hz; exact one_ne_zero hz
    · exact h0
  funext j
  by_cases hj : j = 0
  · subst hj; simp [hr0]
  · rw [Pi.single_eq_of_ne hj]
    have hrest : ∑ k ∈ Finset.univ.erase (0 : Fin d), r k = 0 := by
      have := Finset.add_sum_erase Finset.univ r (Finset.mem_univ (0 : Fin d))
      rw [hsum, hr0] at this; linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hnn k)).mp hrest j
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)

lemma spec_pure [NeZero d] (v : Fin d → EuclideanSpace ℂ (Fin d)) (hv : Orthonormal ℂ v) :
    WSSRobust.spec (pureDensity (v 0)) = Pi.single 0 1 := by
  have hex : ∃ r, KWSpectrum.Estimator.IsSpectrumOf (pureDensity (v 0)) r :=
    ⟨_, spectrum_pure_exists v hv⟩
  unfold WSSRobust.spec
  rw [dif_pos hex]
  exact spectrum_pure_unique (v 0) (hv.1 0) _ hex.choose_spec

end PartC

end

noncomputable section

section PartD

open MeasureTheory

variable {d n : ℕ}

lemma partC [NeZero d] (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensityMatrix ρ)
    (v : Fin d → EuclideanSpace ℂ (Fin d)) (hv : WSSRobust.IsSortedEigenbasis ρ v)
    (P : WSSRobust.Protocol d n) :
    ENNReal.ofReal (WSSRobust.spec ρ 0 * (1 - WSSRobust.spec ρ 0) / 2) ≤
      max (WSSRobust.worstRisk P ρ (WSSRobust.marginalClass n ρ 0))
        (WSSRobust.worstRisk P (pureDensity (v 0))
          (WSSRobust.marginalClass n (pureDensity (v 0)) 0)) := by
  have hS := spec_mem ρ hρ v hv
  have hspec0 : WSSRobust.spec (pureDensity (v 0)) = Pi.single 0 1 := spec_pure v hv.1
  set p := WSSRobust.spec ρ with hp
  have hp0 : ∀ k, 0 ≤ p k := hS.2.1
  have hp1 : ∑ k, p k = 1 := hS.2.2
  have hvn : ∀ k, ‖v k‖ = 1 := fun k => hv.1.1 k
  have hp0le : p 0 ≤ 1 := by
    rw [← hp1]; exact Finset.single_le_sum (fun i _ => hp0 i) (Finset.mem_univ 0)
  have h1 : IsDensityMatrix (WSSRobust.eigenMixture n p v) := eigenMixture_density p hp0 hp1 v hvn
  have h2 : IsDensityMatrix (piKron n (pureDensity (v 0))) := pk_density (v 0) (hvn 0)
  have hm1 : WSSRobust.eigenMixture n p v ∈ WSSRobust.marginalClass n ρ 0 := by
    refine ⟨h1, fun i => ?_⟩
    rw [marginal_eigenMixture i p v hvn, ← hv.2, traceDist_self']
  have hm2 : piKron n (pureDensity (v 0)) ∈ WSSRobust.marginalClass n (pureDensity (v 0)) 0 := by
    refine ⟨h2, fun i => ?_⟩
    rw [marginal_pk i (v 0) (hvn 0), traceDist_self']
  have hR1 : WSSRobust.risk P p (WSSRobust.eigenMixture n p v) ≤
      WSSRobust.worstRisk P ρ (WSSRobust.marginalClass n ρ 0) := by
    unfold WSSRobust.worstRisk
    exact le_iSup₂ (f := fun ω (_ : ω ∈ WSSRobust.marginalClass n ρ 0) =>
      WSSRobust.risk P p ω) _ hm1
  have hR2 : WSSRobust.risk P (Pi.single 0 1) (piKron n (pureDensity (v 0))) ≤
      WSSRobust.worstRisk P (pureDensity (v 0))
        (WSSRobust.marginalClass n (pureDensity (v 0)) 0) := by
    unfold WSSRobust.worstRisk
    rw [hspec0]
    exact le_iSup₂ (f := fun ω (_ : ω ∈ WSSRobust.marginalClass n (pureDensity (v 0)) 0) =>
      WSSRobust.risk P (Pi.single 0 1) ω) _ hm2
  set μ1 := QAlgorithms.Measurements.bornLaw P.povm (WSSRobust.eigenMixture n p v) h1 with hμ1
  set μ2 := QAlgorithms.Measurements.bornLaw P.povm (piKron n (pureDensity (v 0))) h2 with hμ2
  have hrisk1 : WSSRobust.risk P p (WSSRobust.eigenMixture n p v) =
      ∫⁻ o, ENNReal.ofReal (WSSRobust.tvDist (P.estimator o) p) ∂μ1 := by
    unfold WSSRobust.risk; rw [dif_pos h1]
  have hrisk2 : WSSRobust.risk P (Pi.single 0 1) (piKron n (pureDensity (v 0))) =
      ∫⁻ o, ENNReal.ofReal (WSSRobust.tvDist (P.estimator o) (Pi.single 0 1)) ∂μ2 := by
    unfold WSSRobust.risk; rw [dif_pos h2]
  have hμ : ENNReal.ofReal (p 0) • μ2 ≤ μ1 := by
    rw [Measure.le_iff]
    intro B hB
    rw [Measure.smul_apply, smul_eq_mul, hμ1, hμ2,
      QAlgorithms.Measurements.bornLaw_apply _ _ _ B hB,
      QAlgorithms.Measurements.bornLaw_apply _ _ _ B hB, ← ENNReal.ofReal_mul (hp0 0)]
    apply ENNReal.ofReal_le_ofReal
    have hlin := effectProb_sum (P.povm.operator B) p (fun k => piKron n (pureDensity (v k)))
    unfold WSSRobust.eigenMixture
    rw [hlin, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d))]
    have hnn : 0 ≤ ∑ k ∈ Finset.univ.erase (0 : Fin d),
        p k * effectProb (P.povm.operator B) (piKron n (pureDensity (v k))) :=
      Finset.sum_nonneg (fun k _ => mul_nonneg (hp0 k)
        (QAlgorithms.Measurements.born_nonnegative (P.povm.positive B hB)
          (piKron_psd _ (pd_psd (v k)))))
    linarith
  have hf_meas : ∀ t : Fin d → ℝ,
      Measurable (fun o => ENNReal.ofReal (WSSRobust.tvDist (P.estimator o) t)) := by
    intro t
    have hc : Continuous (fun q : Fin d → ℝ => WSSRobust.tvDist q t) := by
      unfold WSSRobust.tvDist; fun_prop
    exact (hc.measurable.comp P.measurable_estimator).ennreal_ofReal
  set A := ∫⁻ o, ENNReal.ofReal (WSSRobust.tvDist (P.estimator o) p) ∂μ2 with hA_def
  set B := ∫⁻ o, ENNReal.ofReal (WSSRobust.tvDist (P.estimator o) (Pi.single 0 1)) ∂μ2
    with hB_def
  have hA : ENNReal.ofReal (p 0) * A ≤ WSSRobust.risk P p (WSSRobust.eigenMixture n p v) := by
    rw [hrisk1, hA_def, ← smul_eq_mul, ← lintegral_smul_measure]
    exact lintegral_mono' hμ le_rfl
  have hprob : IsProbabilityMeasure μ2 := by
    constructor
    rw [hμ2, QAlgorithms.Measurements.bornLaw_apply _ _ _ _ MeasurableSet.univ]
    simp [P.povm.total, effectProb, h2.2]
  have hAB : ENNReal.ofReal (1 - p 0) ≤ A + B := by
    rw [hA_def, hB_def, ← lintegral_add_left (hf_meas p)]
    calc ENNReal.ofReal (1 - p 0) = ∫⁻ _o, ENNReal.ofReal (1 - p 0) ∂μ2 := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := by
        apply lintegral_mono
        intro o
        have hnn1 : 0 ≤ WSSRobust.tvDist (P.estimator o) p := by
          unfold WSSRobust.tvDist; positivity
        have hnn2 : 0 ≤ WSSRobust.tvDist (P.estimator o) (Pi.single 0 1) := by
          unfold WSSRobust.tvDist; positivity
        simp only [Pi.add_apply]
        rw [← ENNReal.ofReal_add hnn1 hnn2]
        apply ENNReal.ofReal_le_ofReal
        rw [← tv_single' p hp0 hp1]
        unfold WSSRobust.tvDist
        rw [← add_div, ← Finset.sum_add_distrib]
        gcongr with i hi
        rw [abs_sub_comm (P.estimator o i) (p i)]
        exact abs_sub_le _ _ _
  have hsum : ENNReal.ofReal (p 0 * (1 - p 0)) ≤
      WSSRobust.risk P p (WSSRobust.eigenMixture n p v) +
        WSSRobust.risk P (Pi.single 0 1) (piKron n (pureDensity (v 0))) := by
    rw [ENNReal.ofReal_mul (hp0 0), hrisk2]
    calc ENNReal.ofReal (p 0) * ENNReal.ofReal (1 - p 0)
        ≤ ENNReal.ofReal (p 0) * (A + B) := by gcongr
      _ = ENNReal.ofReal (p 0) * A + ENNReal.ofReal (p 0) * B := by rw [mul_add]
      _ ≤ WSSRobust.risk P p (WSSRobust.eigenMixture n p v) + B :=
          add_le_add hA (mul_le_of_le_one_left (by positivity) (ENNReal.ofReal_le_one.mpr hp0le))
  have hmax : WSSRobust.risk P p (WSSRobust.eigenMixture n p v) +
        WSSRobust.risk P (Pi.single 0 1) (piKron n (pureDensity (v 0))) ≤
      max (WSSRobust.worstRisk P ρ (WSSRobust.marginalClass n ρ 0))
        (WSSRobust.worstRisk P (pureDensity (v 0))
          (WSSRobust.marginalClass n (pureDensity (v 0)) 0)) * 2 := by
    rw [mul_two]
    exact add_le_add (hR1.trans (le_max_left _ _)) (hR2.trans (le_max_right _ _))
  have hdiv : ENNReal.ofReal (p 0 * (1 - p 0) / 2) = ENNReal.ofReal (p 0 * (1 - p 0)) / 2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [hdiv, ENNReal.div_le_iff (by norm_num) (by norm_num)]
  exact hsum.trans hmax

end PartD

end

end W107P37

open scoped Matrix ENNReal Topology
open Filter MeasureTheory

open WSSRobust
open QAlgorithms QAlgorithms.Schur QAlgorithms.Measurements

theorem solution {d : ℕ} [NeZero d] (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : IsDensityMatrix ρ) (hmixed : spec ρ 0 < 1) (v : Fin d → EuclideanSpace ℂ (Fin d))
    (hv : IsSortedEigenbasis ρ v) (n : ℕ) (hn : 1 ≤ n) :
    (eigenMixture n (spec ρ) v ∈ marginalClass n ρ 0 ∧
      ∀ i : Fin n, marginal i (eigenMixture n (spec ρ) v) = ρ) ∧
    ((∀ lam : Partition d n, outcomeProb (eigenMixture n (spec ρ) v) lam =
        if lam.val.rowLen 0 = n then 1 else 0) ∧
      (∀ lam : Partition d n, lam.val.rowLen 0 = n →
        estimate lam = Pi.single 0 1 ∧ loss (spec ρ) lam = 1 - spec ρ 0) ∧
      expMeas (eigenMixture n (spec ρ) v) (loss (spec ρ)) = 1 - spec ρ 0) ∧
    (∀ P : Protocol d n,
      ENNReal.ofReal (spec ρ 0 * (1 - spec ρ 0) / 2) ≤
        max (worstRisk P ρ (marginalClass n ρ 0))
          (worstRisk P (pureDensity (v 0)) (marginalClass n (pureDensity (v 0)) 0))) := by
  have hS := W107P37.spec_mem ρ hρ v hv
  have hp0 : ∀ k, 0 ≤ spec ρ k := hS.2.1
  have hp1 : ∑ k, spec ρ k = 1 := hS.2.2
  have hvn : ∀ k, ‖v k‖ = 1 := fun k => hv.1.1 k
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · refine ⟨W107P37.eigenMixture_density _ hp0 hp1 v hvn, fun i => ?_⟩
    rw [W107P37.marginal_eigenMixture i _ v hvn, ← hv.2, W107P37.traceDist_self']
  · intro i
    rw [W107P37.marginal_eigenMixture i _ v hvn, ← hv.2]
  · intro lam
    exact W107P37.outcomeProb_eigenMixture _ hp1 v hvn lam
  · intro lam hlam
    refine ⟨W107P37.estimate_row lam hn hlam, ?_⟩
    unfold loss
    rw [W107P37.estimate_row lam hn hlam, W107P37.tv_single _ hp0 hp1]
  · exact W107P37.expMeas_eigenMixture hn _ hp0 hp1 v hvn
  · intro P
    exact W107P37.partC ρ hρ v hv P
