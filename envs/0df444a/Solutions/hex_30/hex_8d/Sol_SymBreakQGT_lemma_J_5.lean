-- Prove2me | solution 1 for SymBreakQGT.lemma_J_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T13:05:37.709931+00:00
-- url     : https://prove2.me/submissions/ac66f040-4e6e-4118-8bd5-0d3b8ea6a93e

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_ac.hex_3b.Def_SymBreakQGT_QLAN
import Definitions.hex_29.hex_d3.Def_SymBreakQGT_SchurBlock
import Definitions.hex_cf.hex_3f.Def_SymBreakQGT_Excitation

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

open SymBreakQGT OneHalfDeFinetti

namespace J5Aux

variable {D : ℕ}

/-- `⊗_c M_c` on `H^{⊗n}` (slots = cells). -/
def tprod {lam : Fin D → ℕ} (M : Cell lam → Matrix (Fin D) (Fin D) ℂ) :
    Matrix (SlotIdx lam) (SlotIdx lam) ℂ :=
  Matrix.of fun x y => ∏ c, M c (x c) (y c)

lemma tprod_mul {lam : Fin D → ℕ} (M N : Cell lam → Matrix (Fin D) (Fin D) ℂ) :
    tprod M * tprod N = tprod (fun c => M c * N c) := by
  classical
  ext x z
  simp only [tprod, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.prod_mul_distrib]

lemma dpi_eq {lam : Fin D → ℕ} (X : Matrix (Fin D) (Fin D) ℂ) :
    dpi lam X = ∑ c0, tprod (Function.update (fun _ => (1 : Matrix (Fin D) (Fin D) ℂ)) c0 X) := by
  classical
  ext x y
  simp only [dpi, tprod, Matrix.of_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro c0 _
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c0)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro c hc
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
  simp [Matrix.one_apply]

lemma cellPow_mul_dpi {lam : Fin D → ℕ} (h X : Matrix (Fin D) (Fin D) ℂ) (hh : hᴴ * h = 1) :
    cellPow lam h * dpi lam X = dpi lam (h * X * hᴴ) * cellPow lam h := by
  classical
  rw [dpi_eq, dpi_eq, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c0 _
  rw [show cellPow lam h = tprod (fun _ => h) from rfl, tprod_mul, tprod_mul]
  congr 1
  funext c
  by_cases hc : c = c0
  · subst hc
    simp [Matrix.mul_assoc, hh]
  · simp [Function.update_of_ne hc]

lemma cellPow_mul {lam : Fin D → ℕ} (A B : Matrix (Fin D) (Fin D) ℂ) :
    cellPow lam A * cellPow lam B = cellPow lam (A * B) := by
  rw [show cellPow lam A = tprod (fun _ => A) from rfl,
    show cellPow lam B = tprod (fun _ => B) from rfl, tprod_mul]
  rfl

lemma cellPow_one {lam : Fin D → ℕ} : cellPow lam (1 : Matrix (Fin D) (Fin D) ℂ) = 1 := by
  classical
  ext x y
  simp only [cellPow, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [if_neg hxy]
    obtain ⟨c, hc⟩ : ∃ c, x c ≠ y c := by
      by_contra hne
      exact hxy (funext fun c => by_contra fun h => hne ⟨c, h⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc])

lemma cellPow_conjTranspose {lam : Fin D → ℕ} (A : Matrix (Fin D) (Fin D) ℂ) :
    (cellPow lam A)ᴴ = cellPow lam Aᴴ := by
  ext x y
  simp [cellPow, Matrix.conjTranspose_apply, star_prod]

lemma dpi_add {lam : Fin D → ℕ} (X Y : Matrix (Fin D) (Fin D) ℂ) :
    dpi lam (X + Y) = dpi lam X + dpi lam Y := by
  ext x y
  simp [dpi, add_mul, Finset.sum_add_distrib]

lemma dpi_smul {lam : Fin D → ℕ} (a : ℂ) (X : Matrix (Fin D) (Fin D) ℂ) :
    dpi lam (a • X) = a • dpi lam X := by
  ext x y
  simp [dpi, Finset.mul_sum, mul_assoc]

lemma dpi_zero {lam : Fin D → ℕ} : dpi lam (0 : Matrix (Fin D) (Fin D) ℂ) = 0 := by
  ext x y
  simp [dpi]

lemma dpi_sum {lam : Fin D → ℕ} {ι : Type*} (s : Finset ι) (X : ι → Matrix (Fin D) (Fin D) ℂ) :
    dpi lam (∑ i ∈ s, X i) = ∑ i ∈ s, dpi lam (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dpi_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dpi_add, ih]


lemma conj_single_support {μ : Fin D → ℝ} (h : Matrix (Fin D) (Fin D) ℂ) (hh : h ∈ lAlg μ)
    (p q u v : Fin D) (hY : (h * Matrix.single u v (1:ℂ) * hᴴ) p q ≠ 0) : μ p = μ u ∧ μ q = μ v := by
  have hh' : ∀ i j, μ i ≠ μ j → h i j = 0 := hh
  rw [Matrix.mul_apply] at hY
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hY
  rw [Matrix.mul_apply, Finset.sum_mul] at ht
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  rw [Matrix.single_apply] at hs
  by_cases hst : u = s ∧ v = t
  · obtain ⟨rfl, rfl⟩ := hst
    constructor
    · by_contra hne
      apply hs
      rw [hh' _ _ hne]
      simp
    · by_contra hne
      apply hs
      rw [Matrix.conjTranspose_apply, hh' q v hne]
      simp
  · exact absurd (by simp [hst]) hs

lemma blockAvg_congr {μ : Fin D → ℝ} {lam : Fin D → ℕ} {k k' : Fin D} (h : μ k = μ k') :
    blockAvg μ lam k = blockAvg μ lam k' := by
  unfold blockAvg
  rw [h]

lemma Lmat_single {μ : Fin D → ℝ} {lam : Fin D → ℕ} (b : JMode μ) :
    Lmat μ lam (Pi.single b 1) =
      ((Real.sqrt (blockGap μ lam b.1.1 b.1.2))⁻¹ : ℂ) • Matrix.single b.1.2 b.1.1 (1:ℂ) := by
  classical
  unfold Lmat
  rw [Finset.sum_eq_single b]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · intro hb
    exact absurd (Finset.mem_univ b) hb

lemma hAct_single (μ : Fin D → ℝ) (h : Matrix (Fin D) (Fin D) ℂ) (b a : JMode μ) :
    hAct μ h (Pi.single b 1) a = (h * Matrix.single b.1.2 b.1.1 (1:ℂ) * hᴴ) a.1.2 a.1.1 := by
  classical
  unfold hAct
  have hs : (∑ i : JMode μ, (Pi.single b (1:ℂ) : JMode μ → ℂ) i • Matrix.single i.1.2 i.1.1 (1 : ℂ))
      = Matrix.single b.1.2 b.1.1 1 := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj
      simp [Pi.single_apply, hj]
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  rw [hs]


lemma conj_Lmat_single {μ : Fin D → ℝ} {lam : Fin D → ℕ} (h : Matrix (Fin D) (Fin D) ℂ)
    (hh : h ∈ lAlg μ) (b : JMode μ) :
    h * Lmat μ lam (Pi.single b 1) * hᴴ =
      ∑ a : JMode μ, hAct μ h (Pi.single b 1) a • Lmat μ lam (Pi.single a 1) := by
  classical
  ext p q
  simp only [Lmat_single, hAct_single, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul]
  set Y := h * Matrix.single b.1.2 b.1.1 (1:ℂ) * hᴴ with hYdef
  by_cases hpq : μ p < μ q
  · let a0 : JMode μ := ⟨(q, p), hpq⟩
    rw [Finset.sum_eq_single a0]
    · have e1 : a0.1.1 = q := rfl
      have e2 : a0.1.2 = p := rfl
      rw [e1, e2, Matrix.single_apply_same, mul_one]
      by_cases hY : Y p q = 0
      · rw [hY]
        ring
      · obtain ⟨h1, h2⟩ := conj_single_support h hh p q _ _ hY
        have : blockGap μ lam q p = blockGap μ lam b.1.1 b.1.2 := by
          unfold blockGap
          rw [blockAvg_congr h1, blockAvg_congr h2]
        rw [this]
        ring
    · intro a _ ha
      rw [Matrix.single_apply, if_neg]
      · ring
      · rintro ⟨h1, h2⟩
        exact ha (Subtype.ext (Prod.ext h2 h1))
    · intro h0
      exact absurd (Finset.mem_univ a0) h0
  · have hY : Y p q = 0 := by
      by_contra hY
      obtain ⟨h1, h2⟩ := conj_single_support h hh p q _ _ hY
      apply hpq
      rw [h1, h2]
      exact b.2
    rw [hY, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro a _
    rw [Matrix.single_apply, if_neg]
    · ring
    · rintro ⟨h1, h2⟩
      apply hpq
      rw [← h1, ← h2]
      exact a.2

lemma cellPow_mul_Cj {μ : Fin D → ℝ} {lam : Fin D → ℕ} (h : Matrix (Fin D) (Fin D) ℂ)
    (hh : h ∈ lAlg μ) (hu : hᴴ * h = 1) (b : JMode μ) :
    cellPow lam h * Cj μ lam b =
      (∑ a : JMode μ, hAct μ h (Pi.single b 1) a • Cj μ lam a) * cellPow lam h := by
  unfold Cj Clam
  rw [cellPow_mul_dpi h _ hu, conj_Lmat_single h hh b, dpi_sum]
  simp_rw [dpi_smul]

lemma cellPow_mul_chain {μ : Fin D → ℝ} {lam : Fin D → ℕ} (h : Matrix (Fin D) (Fin D) ℂ)
    (hh : h ∈ lAlg μ) (hu : hᴴ * h = 1) : ∀ {k : ℕ} (β : Fin k → JMode μ),
    cellPow lam h * chainC μ lam β =
      (List.ofFn fun i => ∑ a : JMode μ, hAct μ h (Pi.single (β i) 1) a • Cj μ lam a).prod *
        cellPow lam h
  | 0, β => by simp [chainC]
  | k + 1, β => by
    have ih := cellPow_mul_chain (lam := lam) h hh hu (fun i : Fin k => β i.succ)
    unfold chainC at ih ⊢
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, ← Matrix.mul_assoc,
      cellPow_mul_Cj h hh hu, Matrix.mul_assoc, ih, Matrix.mul_assoc]

lemma prod_ofFn_sum {R : Type*} [Ring R] [Algebra ℂ R] {J : Type*} [Fintype J] :
    ∀ (k : ℕ) (c : Fin k → J → ℂ) (f : J → R),
    (List.ofFn fun i => ∑ a, c i a • f a).prod =
      ∑ α : Fin k → J, (∏ i, c i (α i)) • (List.ofFn fun i => f (α i)).prod
  | 0, c, f => by simp
  | k + 1, c, f => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_sum k (fun i => c i.succ) f]
    rw [← (Fin.consEquiv (fun _ => J)).sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α' _
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.ofFn_succ, List.prod_cons, smul_mul_smul_comm]




lemma dpi_conjTranspose {lam : Fin D → ℕ} (X : Matrix (Fin D) (Fin D) ℂ) :
    (dpi lam X)ᴴ = dpi lam Xᴴ := by
  ext x y
  simp only [dpi, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul', star_prod]
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  apply Finset.prod_congr rfl
  intro c' _
  by_cases h : x c' = y c'
  · simp [h]
  · have h' : ¬ y c' = x c' := fun e => h e.symm
    simp [h, h']

lemma Lmat_conjTranspose {μ : Fin D → ℝ} {lam : Fin D → ℕ} (x : JMode μ → ℂ) :
    (Lmat μ lam x)ᴴ = Umat μ lam (fun j => star (x j)) := by
  unfold Lmat Umat
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.conjTranspose_smul]
  congr 1
  · simp [star_mul']
  · ext p q
    simp [Matrix.single_apply, Matrix.conjTranspose_apply, and_comm]

lemma Clam_conjTranspose {μ : Fin D → ℝ} {lam : Fin D → ℕ} (x : JMode μ → ℂ) :
    (Clam μ lam x)ᴴ = Alam μ lam x := by
  unfold Clam Alam Alin
  rw [dpi_conjTranspose, Lmat_conjTranspose]

lemma tprod_update_add {lam : Fin D → ℕ} (M : Cell lam → Matrix (Fin D) (Fin D) ℂ) (c0 : Cell lam)
    (A B : Matrix (Fin D) (Fin D) ℂ) :
    tprod (Function.update M c0 (A + B)) =
      tprod (Function.update M c0 A) + tprod (Function.update M c0 B) := by
  classical
  have hrest : ∀ (N : Matrix (Fin D) (Fin D) ℂ) (x y : SlotIdx lam),
      ∏ c ∈ Finset.univ.erase c0, Function.update M c0 N c (x c) (y c) =
        ∏ c ∈ Finset.univ.erase c0, M c (x c) (y c) := by
    intro N x y
    apply Finset.prod_congr rfl
    intro c hc
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
  ext x y
  simp only [tprod, Matrix.of_apply, Matrix.add_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c0),
    ← Finset.mul_prod_erase Finset.univ (fun c => Function.update M c0 A c (x c) (y c))
      (Finset.mem_univ c0),
    ← Finset.mul_prod_erase Finset.univ (fun c => Function.update M c0 B c (x c) (y c))
      (Finset.mem_univ c0)]
  simp only [Function.update_self, Matrix.add_apply]
  rw [hrest, hrest, hrest]
  ring

lemma tprod_update_sub {lam : Fin D → ℕ} (M : Cell lam → Matrix (Fin D) (Fin D) ℂ) (c0 : Cell lam)
    (A B : Matrix (Fin D) (Fin D) ℂ) :
    tprod (Function.update M c0 A) - tprod (Function.update M c0 B) =
      tprod (Function.update M c0 (A - B)) := by
  have := tprod_update_add M c0 (A - B) B
  rw [sub_add_cancel] at this
  rw [this]
  abel

lemma dpi_comm {lam : Fin D → ℕ} (X Y : Matrix (Fin D) (Fin D) ℂ) :
    dpi lam X * dpi lam Y - dpi lam Y * dpi lam X = dpi lam (X * Y - Y * X) := by
  classical
  set U : Cell lam → Matrix (Fin D) (Fin D) ℂ → Cell lam → Matrix (Fin D) (Fin D) ℂ :=
    fun c0 Z => Function.update (fun _ => (1 : Matrix (Fin D) (Fin D) ℂ)) c0 Z with hU
  have hd : ∀ Z, dpi lam Z = ∑ c0, tprod (U c0 Z) := fun Z => dpi_eq Z
  rw [hd, hd, hd, Finset.sum_mul_sum, Finset.sum_mul_sum]
  rw [Finset.sum_comm (f := fun i j => tprod (U i Y) * tprod (U j X))]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c0 _
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single c0]
  · rw [tprod_mul, tprod_mul]
    have e1 : (fun c => U c0 X c * U c0 Y c) = U c0 (X * Y) := by
      funext c
      by_cases hc : c = c0
      · subst hc
        simp [hU]
      · simp [hU, Function.update_of_ne hc]
    have e2 : (fun c => U c0 Y c * U c0 X c) = U c0 (Y * X) := by
      funext c
      by_cases hc : c = c0
      · subst hc
        simp [hU]
      · simp [hU, Function.update_of_ne hc]
    rw [e1, e2, hU]
    exact tprod_update_sub _ c0 _ _
  · intro c1 _ hc1
    rw [tprod_mul, tprod_mul, sub_eq_zero]
    congr 1
    funext c
    by_cases hc : c = c0
    · subst hc
      simp [hU, Function.update_of_ne (Ne.symm hc1)]
    · by_cases hc' : c = c1
      · subst hc'
        simp [hU, Function.update_of_ne hc]
      · simp [hU, Function.update_of_ne hc, Function.update_of_ne hc']
  · intro h0
    exact absurd (Finset.mem_univ c0) h0


lemma dpi_comm_mulVec {lam : Fin D → ℕ} (X Y : Matrix (Fin D) (Fin D) ℂ) (v : SlotIdx lam → ℂ) :
    dpi lam X *ᵥ (dpi lam Y *ᵥ v) = dpi lam Y *ᵥ (dpi lam X *ᵥ v) + dpi lam (X * Y - Y * X) *ᵥ v := by
  rw [← dpi_comm, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  abel

lemma bracket_nPlus_lAlg {μ : Fin D → ℝ} {U L : Matrix (Fin D) (Fin D) ℂ} (hU : U ∈ nPlus μ)
    (hL : L ∈ lAlg μ) : U * L - L * U ∈ nPlus μ := by
  have hU' : ∀ i j, ¬ μ j < μ i → U i j = 0 := hU
  have hL' : ∀ i j, μ i ≠ μ j → L i j = 0 := hL
  intro i j hij
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  have h1 : ∀ k, U i k * L k j = 0 := by
    intro k
    by_cases hk : μ k < μ i
    · by_cases hkj : μ k = μ j
      · exact absurd (by rw [← hkj]; exact hk) hij
      · rw [hL' k j hkj, mul_zero]
    · rw [hU' i k hk, zero_mul]
  have h2 : ∀ k, L i k * U k j = 0 := by
    intro k
    by_cases hik : μ i = μ k
    · by_cases hkj : μ j < μ k
      · exact absurd (by rw [hik]; exact hkj) hij
      · rw [hU' k j hkj, mul_zero]
    · rw [hL' i k hik, zero_mul]
  simp [h1, h2]

lemma bracket_lAlg_nMinus {μ : Fin D → ℝ} {L X : Matrix (Fin D) (Fin D) ℂ} (hL : L ∈ lAlg μ)
    (hX : X ∈ nMinus μ) : L * X - X * L ∈ nMinus μ := by
  have hX' : ∀ i j, ¬ μ i < μ j → X i j = 0 := hX
  have hL' : ∀ i j, μ i ≠ μ j → L i j = 0 := hL
  intro i j hij
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  have h1 : ∀ k, L i k * X k j = 0 := by
    intro k
    by_cases hik : μ i = μ k
    · by_cases hkj : μ k < μ j
      · exact absurd (by rw [hik]; exact hkj) hij
      · rw [hX' k j hkj, mul_zero]
    · rw [hL' i k hik, zero_mul]
  have h2 : ∀ k, X i k * L k j = 0 := by
    intro k
    by_cases hk : μ i < μ k
    · by_cases hkj : μ k = μ j
      · exact absurd (by rw [← hkj]; exact hk) hij
      · rw [hL' k j hkj, mul_zero]
    · rw [hX' i k hk, zero_mul]
  simp [h1, h2]

lemma projMinus_mem {μ : Fin D → ℝ} (X : Matrix (Fin D) (Fin D) ℂ) : projMinus μ X ∈ nMinus μ := by
  intro i j h
  simp [projMinus, h]

lemma projZero_mem {μ : Fin D → ℝ} (X : Matrix (Fin D) (Fin D) ℂ) : projZero μ X ∈ lAlg μ := by
  intro i j h
  simp [projZero, h]

lemma projPlus_mem {μ : Fin D → ℝ} (X : Matrix (Fin D) (Fin D) ℂ) : projPlus μ X ∈ nPlus μ := by
  intro i j h
  simp [projPlus, h]

lemma proj_decomp {μ : Fin D → ℝ} (X : Matrix (Fin D) (Fin D) ℂ) :
    X = projMinus μ X + projZero μ X + projPlus μ X := by
  ext i j
  simp only [projMinus, projZero, projPlus, Matrix.add_apply, Matrix.of_apply]
  rcases lt_trichotomy (μ i) (μ j) with h | h | h
  · rw [if_pos h, if_neg (ne_of_lt h), if_neg (not_lt_of_gt h)]
    ring
  · rw [if_neg (lt_irrefl _ |> fun hh => by rw [h]; exact hh), if_pos h,
      if_neg (by rw [h]; exact lt_irrefl _)]
    ring
  · rw [if_neg (not_lt_of_gt h), if_neg (ne_of_gt h), if_pos h]
    ring

lemma Lmat_mem {μ : Fin D → ℝ} {lam : Fin D → ℕ} (x : JMode μ → ℂ) : Lmat μ lam x ∈ nMinus μ := by
  intro a b hab
  by_contra h
  apply hab
  unfold Lmat at h
  rw [Matrix.sum_apply] at h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.smul_apply, Matrix.single_apply] at hj
  by_cases hh : j.1.2 = a ∧ j.1.1 = b
  · obtain ⟨h1, h2⟩ := hh
    rw [← h1, ← h2]
    exact j.2
  · simp [hh] at hj

lemma Umat_mem {μ : Fin D → ℝ} {lam : Fin D → ℕ} (w : JMode μ → ℂ) : Umat μ lam w ∈ nPlus μ := by
  intro a b hab
  by_contra h
  apply hab
  unfold Umat at h
  rw [Matrix.sum_apply] at h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.smul_apply, Matrix.single_apply] at hj
  by_cases hh : j.1.1 = a ∧ j.1.2 = b
  · obtain ⟨h1, h2⟩ := hh
    rw [← h1, ← h2]
    exact j.2
  · simp [hh] at hj


lemma dpi_single_mulVec {lam : Fin D → ℕ} (a b : Fin D) (v : SlotIdx lam → ℂ) (x : SlotIdx lam) :
    (dpi lam (Matrix.single a b (1:ℂ)) *ᵥ v) x =
      ∑ c, if x c = a then v (Function.update x c b) else 0 := by
  classical
  simp only [Matrix.mulVec, dotProduct, dpi, Matrix.of_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_eq_single (Function.update x c b)]
  · by_cases hxa : x c = a
    · have hp : ∏ c' ∈ Finset.univ.erase c,
          (if x c' = Function.update x c b c' then (1:ℂ) else 0) = 1 := by
        apply Finset.prod_eq_one
        intro c' hc'
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hc'), if_pos rfl]
      rw [hp, Function.update_self, Matrix.single_apply, if_pos ⟨hxa.symm, rfl⟩, if_pos hxa]
      ring
    · rw [Function.update_self, Matrix.single_apply, if_neg (fun h => hxa h.1.symm), if_neg hxa]
      ring
  · intro y _ hy
    rw [Matrix.single_apply]
    by_cases hyc : a = x c ∧ b = y c
    · have : ∃ c', c' ≠ c ∧ x c' ≠ y c' := by
        by_contra hne
        apply hy
        funext c'
        by_cases hc' : c' = c
        · subst hc'
          rw [Function.update_self]
          exact hyc.2.symm
        · rw [Function.update_of_ne hc']
          by_contra h'
          exact hne ⟨c', hc', fun e => h' e.symm⟩
      obtain ⟨c', hc', hxy⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hc', Finset.mem_univ _⟩) (by simp [hxy])]
      ring
    · rw [if_neg hyc]
      ring
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma colMat_update_ne {lam : Fin D → ℕ} (x : SlotIdx lam) (c : Cell lam) (b : Fin D) (j : ℕ)
    (hj : j ≠ c.1.2) : colMat lam (Function.update x c b) j = colMat lam x j := by
  ext r s
  unfold colMat
  simp only [Matrix.of_apply]
  by_cases h : (r, j) ∈ cells lam
  · rw [dif_pos h, dif_pos h, Function.update_of_ne]
    intro e
    apply hj
    rw [← e]
  · rw [dif_neg h, dif_neg h]

lemma colMat_update_eq {lam : Fin D → ℕ} (x : SlotIdx lam) (c : Cell lam) (b : Fin D) :
    colMat lam (Function.update x c b) c.1.2 =
      (colMat lam x c.1.2).updateRow c.1.1 (Pi.single b 1) := by
  ext r s
  unfold colMat
  simp only [Matrix.of_apply, Matrix.updateRow_apply]
  by_cases hr : r = c.1.1
  · subst hr
    have hc : (c.1.1, c.1.2) ∈ cells lam := c.2
    have e : (⟨(c.1.1, c.1.2), hc⟩ : Cell lam) = c := rfl
    rw [if_pos rfl, dif_pos hc, e, Function.update_self]
    by_cases hbs : b = s
    · subst hbs
      simp
    · rw [if_neg hbs, Pi.single_apply, if_neg (fun h => hbs h.symm)]
  · rw [if_neg hr]
    by_cases h : (r, c.1.2) ∈ cells lam
    · rw [dif_pos h, dif_pos h, Function.update_of_ne]
      intro e
      apply hr
      rw [← e]
    · rw [dif_neg h, dif_neg h]

lemma hwVec_update {lam : Fin D → ℕ} (x : SlotIdx lam) (c : Cell lam) (b : Fin D) :
    hwVec lam (Function.update x c b) =
      ((colMat lam x c.1.2).updateRow c.1.1 (Pi.single b 1)).det *
        ∏ j ∈ (Finset.range (∑ i, lam i)).erase c.1.2, (colMat lam x j).det := by
  unfold hwVec
  have hc : c.1.2 ∈ Finset.range (∑ i, lam i) := by
    have := c.2
    unfold cells at this
    exact (Finset.mem_product.mp (Finset.mem_filter.mp this).1).2
  rw [← Finset.mul_prod_erase _ _ hc, colMat_update_eq]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [colMat_update_ne x c b j (Finset.ne_of_mem_erase hj)]

lemma col_sum_zero {lam : Fin D → ℕ} (hlam : ∀ i j : Fin D, i ≤ j → lam j ≤ lam i)
    (x : SlotIdx lam) (j : ℕ) (hj : j < ∑ i, lam i) (a b : Fin D) (hab : a < b) :
    ∑ r : Fin D, (if h : (r, j) ∈ cells lam then (if x ⟨(r, j), h⟩ = a then
      ((colMat lam x j).updateRow r (Pi.single b 1)).det else 0) else 0) = 0 := by
  classical
  set M := colMat lam x j with hM
  have hadj : ∑ r, M r a * (M.updateRow r (Pi.single b 1)).det = 0 := by
    have h1 : ∀ r, (M.updateRow r (Pi.single b 1)).det = M.adjugate b r :=
      fun r => (Matrix.adjugate_apply M b r).symm
    simp_rw [h1]
    have h2 := congrFun (congrFun (Matrix.adjugate_mul M) b) a
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_ne (ne_of_gt hab), smul_zero] at h2
    rw [← h2]
    apply Finset.sum_congr rfl
    intro r _
    ring
  refine Eq.trans ?_ hadj
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : (r, j) ∈ cells lam
  · rw [dif_pos h]
    have hMr : M r a = if x ⟨(r, j), h⟩ = a then 1 else 0 := by
      simp only [hM, colMat, Matrix.of_apply, dif_pos h]
    rw [hMr]
    split_ifs <;> simp
  · rw [dif_neg h]
    have hMr : M r a = if r = a then 1 else 0 := by
      simp only [hM, colMat, Matrix.of_apply, dif_neg h]
    rw [hMr]
    by_cases hra : r = a
    · subst hra
      have hb : (b, j) ∉ cells lam := by
        intro hb
        apply h
        unfold cells at hb ⊢
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
          true_and] at hb ⊢
        exact ⟨hb.1, lt_of_lt_of_le hb.2 (hlam _ _ (le_of_lt hab))⟩
      rw [if_pos rfl, one_mul]
      symm
      apply Matrix.det_zero_of_row_eq (ne_of_lt hab)
      ext s
      rw [Matrix.updateRow_self, Matrix.updateRow_ne (ne_of_gt hab)]
      simp only [hM, colMat, Matrix.of_apply, dif_neg hb, Pi.single_apply]
      by_cases hs : s = b
      · subst hs
        simp
      · rw [if_neg hs, if_neg (fun e => hs e.symm)]
    · rw [if_neg hra, zero_mul]


lemma dpi_single_hwVec {lam : Fin D → ℕ} (hlam : ∀ i j : Fin D, i ≤ j → lam j ≤ lam i) (a b : Fin D)
    (hab : a < b) : dpi lam (Matrix.single a b (1:ℂ)) *ᵥ hwVec lam = 0 := by
  classical
  funext x
  rw [dpi_single_mulVec, Pi.zero_apply]
  let F : Fin D × ℕ → ℂ := fun p => if h : p ∈ cells lam then
    (if x ⟨p, h⟩ = a then hwVec lam (Function.update x ⟨p, h⟩ b) else 0) else 0
  have h1 : (∑ c : Cell lam, if x c = a then hwVec lam (Function.update x c b) else 0) =
      ∑ p ∈ cells lam, F p := by
    rw [← Finset.sum_coe_sort (cells lam) F]
    apply Finset.sum_congr rfl
    intro c _
    simp [F, c.2]
  have h2 : ∑ p ∈ cells lam, F p = ∑ p ∈ (Finset.univ ×ˢ Finset.range (∑ i, lam i)), F p := by
    apply Finset.sum_subset
    · intro p hp
      unfold cells at hp
      exact (Finset.mem_filter.mp hp).1
    · intro p _ hp
      simp [F, hp]
  rw [h1, h2, Finset.sum_product, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  have hcol := col_sum_zero hlam x j (Finset.mem_range.mp hj) a b hab
  calc ∑ r : Fin D, F (r, j) = (∏ j' ∈ (Finset.range (∑ i, lam i)).erase j, (colMat lam x j').det) *
        ∑ r : Fin D, (if h : (r, j) ∈ cells lam then (if x ⟨(r, j), h⟩ = a then
          ((colMat lam x j).updateRow r (Pi.single b 1)).det else 0) else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        by_cases h : (r, j) ∈ cells lam
        · simp only [F, dif_pos h]
          by_cases hxa : x ⟨(r, j), h⟩ = a
          · rw [if_pos hxa, if_pos hxa, hwVec_update]
            exact mul_comm _ _
          · rw [if_neg hxa, if_neg hxa, mul_zero]
        · simp only [F, dif_neg h, mul_zero]
    _ = 0 := by rw [hcol, mul_zero]

lemma dpi_nPlus_hwVec {μ : Fin D → ℝ} (hμ : Antitone μ) {lam : Fin D → ℕ}
    (hlam : ∀ i j : Fin D, i ≤ j → lam j ≤ lam i) (U : Matrix (Fin D) (Fin D) ℂ)
    (hU : U ∈ nPlus μ) : dpi lam U *ᵥ hwVec lam = 0 := by
  classical
  have hU' : ∀ i j, ¬ μ j < μ i → U i j = 0 := hU
  have hdec : U = ∑ a, ∑ b, U a b • Matrix.single a b (1:ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single U]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hdec, dpi_sum, Matrix.sum_mulVec]
  apply Finset.sum_eq_zero
  intro a _
  rw [dpi_sum, Matrix.sum_mulVec]
  apply Finset.sum_eq_zero
  intro b _
  rw [dpi_smul, Matrix.smul_mulVec]
  by_cases hab : μ b < μ a
  · have hlt : a < b := by
      rcases lt_or_ge a b with h | h
      · exact h
      · exact absurd (hμ h) (not_le.mpr hab)
    rw [dpi_single_hwVec hlam a b hlt, smul_zero]
  · rw [hU' a b hab, zero_smul]

lemma nPlus_kills_word {μ : Fin D → ℝ} (hμ : Antitone μ) {lam : Fin D → ℕ}
    (hlam : ∀ i j : Fin D, i ≤ j → lam j ≤ lam i) :
    ∀ (Ls : List (Matrix (Fin D) (Fin D) ℂ)), (∀ L ∈ Ls, L ∈ lAlg μ) →
      ∀ U ∈ nPlus μ, dpi lam U *ᵥ (opWord lam Ls *ᵥ vlam lam) = 0
  | [], _, U, hU => by
    simp only [opWord, List.map_nil, List.prod_nil, Matrix.one_mulVec]
    unfold vlam
    rw [Matrix.mulVec_smul, dpi_nPlus_hwVec hμ hlam U hU, smul_zero]
  | L :: Ls, hLs, U, hU => by
    simp only [opWord, List.map_cons, List.prod_cons]
    rw [← Matrix.mulVec_mulVec, dpi_comm_mulVec]
    have hL : L ∈ lAlg μ := hLs L (List.mem_cons_self ..)
    have hLs' : ∀ L' ∈ Ls, L' ∈ lAlg μ := fun L' h => hLs L' (List.mem_cons_of_mem _ h)
    have e1 := nPlus_kills_word hμ hlam Ls hLs' U hU
    have e2 := nPlus_kills_word hμ hlam Ls hLs' _ (bracket_nPlus_lAlg hU hL)
    simp only [opWord] at e1 e2
    rw [e1, e2, Matrix.mulVec_zero, add_zero]

lemma nPlus_kills_Elam {μ : Fin D → ℝ} (hμ : Antitone μ) {lam : Fin D → ℕ}
    (hlam : ∀ i j : Fin D, i ≤ j → lam j ≤ lam i) (U : Matrix (Fin D) (Fin D) ℂ)
    (hU : U ∈ nPlus μ) (ξ : SlotIdx lam → ℂ) (hξ : ξ ∈ Elam μ lam) : dpi lam U *ᵥ ξ = 0 := by
  have key : {u | ∃ Ls : List (Matrix (Fin D) (Fin D) ℂ), (∀ L ∈ Ls, L ∈ lAlg μ) ∧
      u = opWord lam Ls *ᵥ vlam lam} ⊆ (LinearMap.ker (Matrix.mulVecLin (dpi lam U)) : Set _) := by
    rintro _ ⟨Ls, hLs, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact nPlus_kills_word hμ hlam Ls hLs U hU
  have := (Submodule.span_le.mpr key) hξ
  rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this

lemma Elam_lInv {μ : Fin D → ℝ} {lam : Fin D → ℕ} (L : Matrix (Fin D) (Fin D) ℂ) (hL : L ∈ lAlg μ)
    (ξ : SlotIdx lam → ℂ) (hξ : ξ ∈ Elam μ lam) : dpi lam L *ᵥ ξ ∈ Elam μ lam := by
  have key : {u | ∃ Ls : List (Matrix (Fin D) (Fin D) ℂ), (∀ L ∈ Ls, L ∈ lAlg μ) ∧
      u = opWord lam Ls *ᵥ vlam lam} ⊆
        ((Elam μ lam).comap (Matrix.mulVecLin (dpi lam L)) : Set _) := by
    rintro _ ⟨Ls, hLs, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply]
    apply Submodule.subset_span
    refine ⟨L :: Ls, ?_, ?_⟩
    · intro L' hL'
      rcases List.mem_cons.mp hL' with h | h
      · rw [h]
        exact hL
      · exact hLs L' h
    · simp only [opWord, List.map_cons, List.prod_cons, Matrix.mulVec_mulVec]
  exact (Submodule.span_le.mpr key) hξ


lemma Fk_gen {μ : Fin D → ℝ} {lam : Fin D → ℕ} {k : ℕ} (Xs : List (Matrix (Fin D) (Fin D) ℂ))
    (hlen : Xs.length ≤ k) (hXs : ∀ X ∈ Xs, X ∈ nMinus μ) (ξ : SlotIdx lam → ℂ)
    (hξ : ξ ∈ Elam μ lam) : opWord lam Xs *ᵥ ξ ∈ Fk μ lam k :=
  Submodule.subset_span ⟨Xs, ξ, hlen, hXs, hξ, rfl⟩

lemma Fk_mono {μ : Fin D → ℝ} {lam : Fin D → ℕ} {k k' : ℕ} (h : k ≤ k') :
    Fk μ lam k ≤ Fk μ lam k' := by
  apply Submodule.span_mono
  rintro _ ⟨Xs, ξ, hlen, hXs, hξ, rfl⟩
  exact ⟨Xs, ξ, le_trans hlen h, hXs, hξ, rfl⟩

lemma Fk_induct {μ : Fin D → ℝ} {lam : Fin D → ℕ} {k : ℕ}
    (M : Matrix (SlotIdx lam) (SlotIdx lam) ℂ) (P : Submodule ℂ (SlotIdx lam → ℂ))
    (hgen : ∀ (Xs : List (Matrix (Fin D) (Fin D) ℂ)) (ξ : SlotIdx lam → ℂ), Xs.length ≤ k →
      (∀ X ∈ Xs, X ∈ nMinus μ) → ξ ∈ Elam μ lam → M *ᵥ (opWord lam Xs *ᵥ ξ) ∈ P)
    (v : SlotIdx lam → ℂ) (hv : v ∈ Fk μ lam k) : M *ᵥ v ∈ P := by
  have key : {u | ∃ (Xs : List (Matrix (Fin D) (Fin D) ℂ)) (ξ : SlotIdx lam → ℂ),
      Xs.length ≤ k ∧ (∀ X ∈ Xs, X ∈ nMinus μ) ∧ ξ ∈ Elam μ lam ∧ u = opWord lam Xs *ᵥ ξ} ⊆
        (P.comap (Matrix.mulVecLin M) : Set _) := by
    rintro _ ⟨Xs, ξ, hlen, hXs, hξ, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply]
    exact hgen Xs ξ hlen hXs hξ
  exact (Submodule.span_le.mpr key) hv

lemma nMinus_raise {μ : Fin D → ℝ} {lam : Fin D → ℕ} {k : ℕ} (X : Matrix (Fin D) (Fin D) ℂ)
    (hX : X ∈ nMinus μ) (v : SlotIdx lam → ℂ) (hv : v ∈ Fk μ lam k) :
    dpi lam X *ᵥ v ∈ Fk μ lam (k + 1) := by
  apply Fk_induct _ _ _ v hv
  intro Xs ξ hlen hXs hξ
  rw [Matrix.mulVec_mulVec]
  have e : dpi lam X * opWord lam Xs = opWord lam (X :: Xs) := by simp [opWord]
  rw [e]
  apply Fk_gen _ (by simp; omega) _ ξ hξ
  intro Y hY
  rcases List.mem_cons.mp hY with h | h
  · rw [h]
    exact hX
  · exact hXs Y h

lemma lAlg_word {μ : Fin D → ℝ} {lam : Fin D → ℕ} (L : Matrix (Fin D) (Fin D) ℂ)
    (hL : L ∈ lAlg μ) : ∀ (Xs : List (Matrix (Fin D) (Fin D) ℂ)), (∀ X ∈ Xs, X ∈ nMinus μ) →
      ∀ ξ ∈ Elam μ lam, dpi lam L *ᵥ (opWord lam Xs *ᵥ ξ) ∈ Fk μ lam Xs.length
  | [], _, ξ, hξ => by
    have := Fk_gen (μ := μ) (k := 0) [] le_rfl (by simp) _ (Elam_lInv L hL ξ hξ)
    simpa [opWord] using this
  | X :: Xs, hXs, ξ, hξ => by
    have hX : X ∈ nMinus μ := hXs X (List.mem_cons_self ..)
    have hXs' : ∀ Y ∈ Xs, Y ∈ nMinus μ := fun Y h => hXs Y (List.mem_cons_of_mem _ h)
    have ih := lAlg_word L hL Xs hXs' ξ hξ
    simp only [opWord] at ih
    simp only [opWord, List.map_cons, List.prod_cons, List.length_cons]
    rw [← Matrix.mulVec_mulVec, dpi_comm_mulVec]
    apply Submodule.add_mem
    · exact nMinus_raise X hX _ ih
    · rw [Matrix.mulVec_mulVec]
      have e : dpi lam (L * X - X * L) * (List.map (dpi lam) Xs).prod =
          opWord lam ((L * X - X * L) :: Xs) := by simp [opWord]
      rw [e]
      apply Fk_gen _ (by simp) _ ξ hξ
      intro Y hY
      rcases List.mem_cons.mp hY with h | h
      · rw [h]
        exact bracket_lAlg_nMinus hL hX
      · exact hXs' Y h

lemma nPlus_word {μ : Fin D → ℝ} (hμ : Antitone μ) {lam : Fin D → ℕ}
    (hlam : ∀ i j : Fin D, i ≤ j → lam j ≤ lam i) :
    ∀ (Xs : List (Matrix (Fin D) (Fin D) ℂ)), (∀ X ∈ Xs, X ∈ nMinus μ) →
      ∀ ξ ∈ Elam μ lam, ∀ U ∈ nPlus μ, dpi lam U *ᵥ (opWord lam Xs *ᵥ ξ) ∈ Fk μ lam Xs.length
  | [], _, ξ, hξ, U, hU => by
    simp only [opWord, List.map_nil, List.prod_nil, Matrix.one_mulVec]
    rw [nPlus_kills_Elam hμ hlam U hU ξ hξ]
    exact Submodule.zero_mem _
  | X :: Xs, hXs, ξ, hξ, U, hU => by
    have hX : X ∈ nMinus μ := hXs X (List.mem_cons_self ..)
    have hXs' : ∀ Y ∈ Xs, Y ∈ nMinus μ := fun Y h => hXs Y (List.mem_cons_of_mem _ h)
    have ih := nPlus_word hμ hlam Xs hXs' ξ hξ U hU
    have ih0 := lAlg_word _ (projZero_mem (μ := μ) (U * X - X * U)) Xs hXs' ξ hξ
    have ihp := nPlus_word hμ hlam Xs hXs' ξ hξ _ (projPlus_mem (μ := μ) (U * X - X * U))
    simp only [opWord] at ih ih0 ihp
    simp only [opWord, List.map_cons, List.prod_cons, List.length_cons]
    rw [← Matrix.mulVec_mulVec, dpi_comm_mulVec]
    apply Submodule.add_mem
    · exact nMinus_raise X hX _ ih
    · rw [proj_decomp (μ := μ) (U * X - X * U), dpi_add, dpi_add, Matrix.add_mulVec,
        Matrix.add_mulVec]
      apply Submodule.add_mem
      apply Submodule.add_mem
      · rw [Matrix.mulVec_mulVec]
        have e : dpi lam (projMinus μ (U * X - X * U)) * (List.map (dpi lam) Xs).prod =
            opWord lam (projMinus μ (U * X - X * U) :: Xs) := by simp [opWord]
        rw [e]
        apply Fk_gen _ (by simp) _ ξ hξ
        intro Y hY
        rcases List.mem_cons.mp hY with h | h
        · rw [h]
          exact projMinus_mem _
        · exact hXs' Y h
      · exact Fk_mono (Nat.le_succ _) ih0
      · exact Fk_mono (Nat.le_succ _) ihp

lemma nPlus_Fk {μ : Fin D → ℝ} (hμ : Antitone μ) {lam : Fin D → ℕ}
    (hlam : ∀ i j : Fin D, i ≤ j → lam j ≤ lam i) {k : ℕ} (U : Matrix (Fin D) (Fin D) ℂ)
    (hU : U ∈ nPlus μ) (v : SlotIdx lam → ℂ) (hv : v ∈ Fk μ lam k) :
    dpi lam U *ᵥ v ∈ Fk μ lam k := by
  apply Fk_induct _ _ _ v hv
  intro Xs ξ hlen hXs hξ
  exact Fk_mono hlen (nPlus_word hμ hlam Xs hXs ξ hξ U hU)



/-- The `diag(μ)`-energy `Σ_c μ_{x_c}` of a basis label `x` of `H^{⊗n}`. -/
noncomputable def energy (μ : Fin D → ℝ) {lam : Fin D → ℕ} (x : SlotIdx lam) : ℝ :=
  ∑ c, μ (x c)

/-- Vectors supported on the basis labels satisfying `P`. -/
def suppSub {lam : Fin D → ℕ} (P : SlotIdx lam → Prop) : Submodule ℂ (SlotIdx lam → ℂ) where
  carrier := {v | ∀ x, ¬ P x → v x = 0}
  add_mem' := by
    intro a b ha hb x hx
    simp [ha x hx, hb x hx]
  zero_mem' := by
    intro x _
    rfl
  smul_mem' := by
    intro c a ha x hx
    simp [ha x hx]

lemma mem_suppSub {lam : Fin D → ℕ} (P : SlotIdx lam → Prop) (v : SlotIdx lam → ℂ) :
    v ∈ suppSub P ↔ ∀ x, ¬ P x → v x = 0 := Iff.rfl

lemma suppSub_mono {lam : Fin D → ℕ} {P Q : SlotIdx lam → Prop} (h : ∀ x, P x → Q x) :
    suppSub P ≤ suppSub Q := by
  intro v hv x hx
  exact hv x (fun hP => hx (h x hP))

lemma energy_diff (μ : Fin D → ℝ) {lam : Fin D → ℕ} (x y : SlotIdx lam) (c : Cell lam)
    (h : ∀ c', c' ≠ c → x c' = y c') : energy μ x - energy μ y = μ (x c) - μ (y c) := by
  unfold energy
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single c]
  · intro c' _ hc'
    rw [h c' hc']
    ring
  · intro hc
    exact absurd (Finset.mem_univ c) hc

lemma hwVec_col {μ : Fin D → ℝ} {lam : Fin D → ℕ} (x : SlotIdx lam) (j : ℕ)
    (hdet : (colMat lam x j).det ≠ 0) :
    ∑ a : Fin D, (if h : (a, j) ∈ cells lam then μ (x ⟨(a, j), h⟩) - μ a else 0) = 0 := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : Fin D → Fin D,
      ∀ a, f a = if h : (a, j) ∈ cells lam then x ⟨(a, j), h⟩ else a := ⟨_, fun a => rfl⟩
  have hM : colMat lam x j = Matrix.of (fun a b => if f a = b then (1 : ℂ) else 0) := by
    ext a b
    by_cases h : (a, j) ∈ cells lam
    · simp [colMat, hf, h]
    · simp [colMat, hf, h]
  have hinj : Function.Injective f := by
    intro a a' hfa
    by_contra hne
    apply hdet
    rw [hM]
    apply Matrix.det_zero_of_row_eq hne
    ext b
    simp [hfa]
  have hbij : Function.Bijective f := hinj.bijective_of_finite
  have hsum : ∑ a, μ (f a) = ∑ a, μ a := Function.Bijective.sum_comp hbij μ
  calc ∑ a : Fin D, (if h : (a, j) ∈ cells lam then μ (x ⟨(a, j), h⟩) - μ a else 0)
      = ∑ a, (μ (f a) - μ a) := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases h : (a, j) ∈ cells lam
        · simp [hf, h]
        · simp [hf, h]
    _ = 0 := by rw [Finset.sum_sub_distrib, hsum, sub_self]

lemma hwVec_energy {μ : Fin D → ℝ} {lam : Fin D → ℕ} (x : SlotIdx lam) (hx : hwVec lam x ≠ 0) :
    energy μ x = ∑ c : Cell lam, μ c.1.1 := by
  classical
  have hcol : ∀ j ∈ Finset.range (∑ i, lam i),
      ∑ a : Fin D, (if h : (a, j) ∈ cells lam then μ (x ⟨(a, j), h⟩) - μ a else 0) = 0 := by
    intro j hj
    apply hwVec_col x j
    unfold hwVec at hx
    exact Finset.prod_ne_zero_iff.mp hx j hj
  let F : Fin D × ℕ → ℝ := fun p => if h : p ∈ cells lam then μ (x ⟨p, h⟩) - μ p.1 else 0
  have h1 : ∑ c : Cell lam, (μ (x c) - μ c.1.1) = ∑ p ∈ cells lam, F p := by
    rw [← Finset.sum_coe_sort (cells lam) F]
    apply Finset.sum_congr rfl
    intro c _
    simp [F, c.2]
  have h2 : ∑ p ∈ cells lam, F p = ∑ p ∈ (Finset.univ ×ˢ Finset.range (∑ i, lam i)), F p := by
    apply Finset.sum_subset
    · intro p hp
      unfold cells at hp
      exact (Finset.mem_filter.mp hp).1
    · intro p _ hp
      simp [F, hp]
  have key : ∑ c : Cell lam, (μ (x c) - μ c.1.1) = 0 := by
    rw [h1, h2, Finset.sum_product, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j hj
    exact hcol j hj
  unfold energy
  rw [Finset.sum_sub_distrib] at key
  linarith



noncomputable def cntR {lam : Fin D → ℕ} (x : SlotIdx lam) (i : Fin D) : ℝ :=
  energy (fun a => if i = a then (1:ℝ) else 0) x

def WS {lam : Fin D → ℕ} (wv : Fin D → ℝ) : Submodule ℂ (SlotIdx lam → ℂ) :=
  suppSub (fun x => ∀ i, cntR x i = wv i)

lemma dpi_diag_apply {lam : Fin D → ℕ} (i : Fin D) (u : SlotIdx lam → ℂ) (x : SlotIdx lam) :
    (dpi lam (Matrix.single i i (1:ℂ)) *ᵥ u) x = (cntR x i : ℂ) * u x := by
  rw [dpi_single_mulVec]
  unfold cntR energy
  rw [Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  dsimp only
  by_cases h : x c = i
  · rw [if_pos h, if_pos h.symm, Complex.ofReal_one, one_mul]
    congr 1
    rw [← h]
    exact Function.update_eq_self c x
  · rw [if_neg h, if_neg (fun e => h e.symm), Complex.ofReal_zero, zero_mul]

lemma isWeightVec_iff {lam : Fin D → ℕ} (wv : Fin D → ℝ) (u : SlotIdx lam → ℂ) :
    IsWeightVec lam wv u ↔ u ≠ 0 ∧ u ∈ WS wv := by
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    intro x hx
    by_contra hux
    apply hx
    intro i
    have h1 := congrFun (h i) x
    rw [dpi_diag_apply, Pi.smul_apply, smul_eq_mul] at h1
    have h2 := mul_right_cancel₀ hux h1
    exact_mod_cast h2
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    intro i
    funext x
    rw [dpi_diag_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hux : u x = 0
    · rw [hux]
      ring
    · have hx : ∀ i, cntR x i = wv i := by
        by_contra hx
        exact hux (h x hx)
      rw [hx i]

lemma dpi_single_WS {lam : Fin D → ℕ} (a b : Fin D) (wv : Fin D → ℝ) (u : SlotIdx lam → ℂ)
    (hu : u ∈ WS wv) :
    dpi lam (Matrix.single a b (1:ℂ)) *ᵥ u ∈ WS (wv + (Pi.single a 1 - Pi.single b 1)) := by
  intro x hx
  rw [dpi_single_mulVec]
  apply Finset.sum_eq_zero
  intro c _
  by_cases hxa : x c = a
  · rw [if_pos hxa]
    by_contra hne
    apply hx
    have hy : ∀ i, cntR (Function.update x c b) i = wv i := by
      by_contra h
      exact hne (hu _ h)
    intro i
    have hd := energy_diff (fun a' => if i = a' then (1:ℝ) else 0) x (Function.update x c b) c
      (fun c' hc' => (Function.update_of_ne hc' b x).symm)
    rw [Function.update_self] at hd
    simp only [hxa] at hd
    have hyi := hy i
    unfold cntR at hyi ⊢
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
    linarith
  · rw [if_neg hxa]

lemma cells_row_count {lam : Fin D → ℕ} (i : Fin D) :
    ∑ c : Cell lam, (if i = c.1.1 then (1:ℝ) else 0) = (lam i : ℝ) := by
  classical
  rw [Finset.sum_coe_sort (cells lam) (fun p => if i = p.1 then (1:ℝ) else 0)]
  unfold cells
  rw [Finset.sum_filter, Finset.sum_product]
  rw [Finset.sum_eq_single i]
  · have hle : lam i ≤ ∑ j, lam j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [if_true]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have e : (Finset.range (∑ j, lam j)).filter (fun j => j < lam i) = Finset.range (lam i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [e, Finset.card_range]
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro j _
    simp [Ne.symm ha]
  · intro h
    exact absurd (Finset.mem_univ i) h

lemma hwVec_WS {lam : Fin D → ℕ} : hwVec lam ∈ WS (lam := lam) (fun i => (lam i : ℝ)) := by
  intro x hx
  by_contra hne
  apply hx
  intro i
  unfold cntR
  rw [hwVec_energy x hne]
  exact cells_row_count i

lemma vlam_WS {lam : Fin D → ℕ} : vlam lam ∈ WS (lam := lam) (fun i => (lam i : ℝ)) := by
  unfold vlam
  exact Submodule.smul_mem _ _ hwVec_WS

lemma vlam_mem {μ : Fin D → ℝ} {lam : Fin D → ℕ} : vlam lam ∈ Elam μ lam :=
  Submodule.subset_span ⟨[], by simp, by simp [opWord]⟩

lemma single_mem_lAlg {μ : Fin D → ℝ} {a b : Fin D} (h : μ a = μ b) :
    Matrix.single a b (1:ℂ) ∈ lAlg μ := by
  intro i j hij
  rw [Matrix.single_apply, if_neg]
  rintro ⟨rfl, rfl⟩
  exact hij h

lemma single_mem_nMinus {μ : Fin D → ℝ} {a b : Fin D} (h : μ a < μ b) :
    Matrix.single a b (1:ℂ) ∈ nMinus μ := by
  intro i j hij
  rw [Matrix.single_apply, if_neg]
  rintro ⟨rfl, rfl⟩
  exact hij h

lemma mat_decomp (L : Matrix (Fin D) (Fin D) ℂ) :
    L = ∑ a, ∑ b, L a b • Matrix.single a b (1:ℂ) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single L]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [Matrix.smul_single, smul_eq_mul, mul_one]

lemma weight_cons {l : ℕ} (base : Fin D → ℝ) (a b : Fin D) (p q : Fin l → Fin D) :
    base + ∑ j : Fin (l + 1), (Pi.single ((Fin.cons a p : Fin (l + 1) → Fin D) j) (1:ℝ) -
      Pi.single ((Fin.cons b q : Fin (l + 1) → Fin D) j) 1)
      = (base + ∑ j, (Pi.single (p j) (1:ℝ) - Pi.single (q j) 1)) + (Pi.single a 1 - Pi.single b 1) := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  abel


def GE (μ : Fin D → ℝ) (lam : Fin D → ℕ) : Set (SlotIdx lam → ℂ) :=
  {u | u ∈ Elam μ lam ∧ ∃ (l : ℕ) (p q : Fin l → Fin D), (∀ j, μ (p j) = μ (q j)) ∧
    u ∈ WS (lam := lam) ((fun i => (lam i : ℝ)) + ∑ j, (Pi.single (p j) (1:ℝ) - Pi.single (q j) 1))}

lemma dpi_lAlg_GE {μ : Fin D → ℝ} {lam : Fin D → ℕ} (L : Matrix (Fin D) (Fin D) ℂ)
    (hL : L ∈ lAlg μ) (u : SlotIdx lam → ℂ) (hu : u ∈ GE μ lam) :
    dpi lam L *ᵥ u ∈ Submodule.span ℂ (GE μ lam) := by
  obtain ⟨huE, l, p, q, hpq, hW⟩ := hu
  have hL' : ∀ i j, μ i ≠ μ j → L i j = 0 := hL
  rw [mat_decomp L, dpi_sum, Matrix.sum_mulVec]
  apply Submodule.sum_mem
  intro a _
  rw [dpi_sum, Matrix.sum_mulVec]
  apply Submodule.sum_mem
  intro b _
  rw [dpi_smul, Matrix.smul_mulVec]
  by_cases hab : μ a = μ b
  · apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨Elam_lInv _ (single_mem_lAlg hab) u huE, l + 1, Fin.cons a p, Fin.cons b q, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hab
      · simpa using hpq j
    · rw [weight_cons]
      exact dpi_single_WS a b _ u hW
  · rw [hL' a b hab, zero_smul]
    exact Submodule.zero_mem _

lemma span_GE_inv {μ : Fin D → ℝ} {lam : Fin D → ℕ} (L : Matrix (Fin D) (Fin D) ℂ)
    (hL : L ∈ lAlg μ) (v : SlotIdx lam → ℂ) (hv : v ∈ Submodule.span ℂ (GE μ lam)) :
    dpi lam L *ᵥ v ∈ Submodule.span ℂ (GE μ lam) := by
  have key : GE μ lam ⊆
      ((Submodule.span ℂ (GE μ lam)).comap (Matrix.mulVecLin (dpi lam L)) : Set _) := by
    intro u hu
    simp only [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply]
    exact dpi_lAlg_GE L hL u hu
  exact (Submodule.span_le.mpr key) hv

lemma Elam_le_GE {μ : Fin D → ℝ} {lam : Fin D → ℕ} :
    Elam μ lam ≤ Submodule.span ℂ (GE μ lam) := by
  have key : ∀ Ls : List (Matrix (Fin D) (Fin D) ℂ), (∀ L ∈ Ls, L ∈ lAlg μ) →
      opWord lam Ls *ᵥ vlam lam ∈ Submodule.span ℂ (GE μ lam) := by
    intro Ls
    induction Ls with
    | nil =>
      intro _
      simp only [opWord, List.map_nil, List.prod_nil, Matrix.one_mulVec]
      apply Submodule.subset_span
      refine ⟨vlam_mem, 0, Fin.elim0, Fin.elim0, fun j => j.elim0, ?_⟩
      simpa using vlam_WS
    | cons L Ls ih =>
      intro hLs
      simp only [opWord, List.map_cons, List.prod_cons]
      rw [← Matrix.mulVec_mulVec]
      have h := ih (fun L' h => hLs L' (List.mem_cons_of_mem _ h))
      simp only [opWord] at h
      exact span_GE_inv L (hLs L (List.mem_cons_self ..)) _ h
  unfold Elam
  rw [Submodule.span_le]
  rintro _ ⟨Ls, hLs, rfl⟩
  exact key Ls hLs

noncomputable def projW {lam : Fin D → ℕ} (wv : Fin D → ℝ) : (SlotIdx lam → ℂ) →ₗ[ℂ] (SlotIdx lam → ℂ) where
  toFun v := fun x => if (∀ i, cntR x i = wv i) then v x else 0
  map_add' := by
    intro u v
    funext x
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' := by
    intro c v
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

lemma projW_self {lam : Fin D → ℕ} (wv : Fin D → ℝ) (u : SlotIdx lam → ℂ) (hu : u ∈ WS wv) :
    projW wv u = u := by
  funext x
  show (if (∀ i, cntR x i = wv i) then u x else 0) = u x
  split_ifs with h
  · rfl
  · exact (hu x h).symm

lemma projW_other {lam : Fin D → ℕ} (wv wv' : Fin D → ℝ) (hne : wv' ≠ wv) (u : SlotIdx lam → ℂ)
    (hu : u ∈ WS wv') : projW wv u = 0 := by
  funext x
  show (if (∀ i, cntR x i = wv i) then u x else 0) = 0
  split_ifs with h
  · by_contra hux
    apply hne
    have h' : ∀ i, cntR x i = wv' i := by
      by_contra h'
      exact hux (hu x h')
    funext i
    rw [← h' i, h i]
  · rfl

lemma Wt_Elam_form {μ : Fin D → ℝ} {lam : Fin D → ℕ} (wt' : Fin D → ℝ)
    (hwt : wt' ∈ Wt lam (Elam μ lam)) :
    ∃ (l : ℕ) (p q : Fin l → Fin D), (∀ j, μ (p j) = μ (q j)) ∧
      wt' = (fun i => (lam i : ℝ)) + ∑ j, (Pi.single (p j) 1 - Pi.single (q j) 1) := by
  obtain ⟨u, huE, hW⟩ := hwt
  rw [isWeightVec_iff] at hW
  obtain ⟨hne, hWS⟩ := hW
  by_contra hform
  apply hne
  have hker : GE μ lam ⊆ (LinearMap.ker (projW (lam := lam) wt') : Set _) := by
    rintro g ⟨-, l, p, q, hpq, hg⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    apply projW_other wt' _ _ g hg
    intro e
    exact hform ⟨l, p, q, hpq, e.symm⟩
  have h1 : u ∈ LinearMap.ker (projW (lam := lam) wt') :=
    (Submodule.span_le.mpr hker) (Elam_le_GE huE)
  rw [LinearMap.mem_ker, projW_self wt' u hWS] at h1
  exact h1

lemma block_sum_form {μ : Fin D → ℝ} {lam : Fin D → ℕ} {l : ℕ} (p q : Fin l → Fin D)
    (hpq : ∀ j, μ (p j) = μ (q j)) (i : Fin D) :
    ∑ j ∈ Finset.univ.filter (fun j => μ j = μ i),
      ((fun i => (lam i : ℝ)) + ∑ t, (Pi.single (p t) (1:ℝ) - Pi.single (q t) 1)) j =
        blockTotal μ lam i := by
  unfold blockTotal
  simp only [Pi.add_apply, Finset.sum_apply, Pi.sub_apply]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp only [Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_filter, Finset.mem_univ,
    true_and]
  simp [hpq]

lemma Elam_span_weight {μ : Fin D → ℝ} {lam : Fin D → ℕ} :
    Submodule.span ℂ {u | u ∈ Elam μ lam ∧ ∃ wt, IsWeightVec lam wt u} = Elam μ lam := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro u ⟨hu, -⟩
    exact hu
  · refine le_trans Elam_le_GE ?_
    rw [Submodule.span_le]
    rintro g ⟨hgE, l, p, q, hpq, hg⟩
    by_cases h0 : g = 0
    · rw [h0]
      exact Submodule.zero_mem _
    · apply Submodule.subset_span
      exact ⟨hgE, _, (isWeightVec_iff _ g).mpr ⟨h0, hg⟩⟩


def GF (μ : Fin D → ℝ) (lam : Fin D → ℕ) (m : ℕ) : Set (SlotIdx lam → ℂ) :=
  {u | u ∈ Fk μ lam m ∧ ∃ wv ∈ Wt lam (Elam μ lam), ∃ (m' : ℕ) (p q : Fin m' → Fin D), m' ≤ m ∧
    (∀ j, μ (p j) < μ (q j)) ∧
      u ∈ WS (lam := lam) (wv + ∑ j, (Pi.single (p j) (1:ℝ) - Pi.single (q j) 1))}

lemma GF_mono {μ : Fin D → ℝ} {lam : Fin D → ℕ} {m m' : ℕ} (h : m ≤ m') :
    GF μ lam m ⊆ GF μ lam m' := by
  rintro u ⟨huF, wv, hwv, m'', p, q, hm, hpq, hW⟩
  exact ⟨Fk_mono h huF, wv, hwv, m'', p, q, le_trans hm h, hpq, hW⟩

lemma dpi_nMinus_GF {μ : Fin D → ℝ} {lam : Fin D → ℕ} {m : ℕ} (X : Matrix (Fin D) (Fin D) ℂ)
    (hX : X ∈ nMinus μ) (u : SlotIdx lam → ℂ) (hu : u ∈ GF μ lam m) :
    dpi lam X *ᵥ u ∈ Submodule.span ℂ (GF μ lam (m + 1)) := by
  obtain ⟨huF, wv, hwv, m', p, q, hm, hpq, hW⟩ := hu
  have hX' : ∀ i j, ¬ μ i < μ j → X i j = 0 := hX
  rw [mat_decomp X, dpi_sum, Matrix.sum_mulVec]
  apply Submodule.sum_mem
  intro a _
  rw [dpi_sum, Matrix.sum_mulVec]
  apply Submodule.sum_mem
  intro b _
  rw [dpi_smul, Matrix.smul_mulVec]
  by_cases hab : μ a < μ b
  · apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨nMinus_raise _ (single_mem_nMinus hab) u huF, wv, hwv, m' + 1, Fin.cons a p,
      Fin.cons b q, by omega, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hab
      · simpa using hpq j
    · rw [weight_cons]
      exact dpi_single_WS a b _ u hW
  · rw [hX' a b hab, zero_smul]
    exact Submodule.zero_mem _

lemma span_GF_inv {μ : Fin D → ℝ} {lam : Fin D → ℕ} {m : ℕ} (X : Matrix (Fin D) (Fin D) ℂ)
    (hX : X ∈ nMinus μ) (v : SlotIdx lam → ℂ) (hv : v ∈ Submodule.span ℂ (GF μ lam m)) :
    dpi lam X *ᵥ v ∈ Submodule.span ℂ (GF μ lam (m + 1)) := by
  have key : GF μ lam m ⊆
      ((Submodule.span ℂ (GF μ lam (m + 1))).comap (Matrix.mulVecLin (dpi lam X)) : Set _) := by
    intro u hu
    simp only [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply]
    exact dpi_nMinus_GF X hX u hu
  exact (Submodule.span_le.mpr key) hv

lemma word_GF {μ : Fin D → ℝ} {lam : Fin D → ℕ} :
    ∀ (Xs : List (Matrix (Fin D) (Fin D) ℂ)), (∀ X ∈ Xs, X ∈ nMinus μ) →
      ∀ ξ, ξ ∈ Elam μ lam → (∃ wt, IsWeightVec lam wt ξ) →
        opWord lam Xs *ᵥ ξ ∈ Submodule.span ℂ (GF μ lam Xs.length)
  | [], _, ξ, hξ, ⟨wt, hwt⟩ => by
    simp only [opWord, List.map_nil, List.prod_nil, Matrix.one_mulVec, List.length_nil]
    apply Submodule.subset_span
    have hW := ((isWeightVec_iff wt ξ).mp hwt).2
    have hF := Fk_gen (μ := μ) (k := 0) [] le_rfl (by simp) ξ hξ
    simp only [opWord, List.map_nil, List.prod_nil, Matrix.one_mulVec] at hF
    exact ⟨hF, wt, ⟨ξ, hξ, hwt⟩, 0, Fin.elim0, Fin.elim0, le_rfl, fun j => j.elim0,
      by simpa using hW⟩
  | X :: Xs, hXs, ξ, hξ, hwt => by
    have hX : X ∈ nMinus μ := hXs X (List.mem_cons_self ..)
    have hXs' : ∀ Y ∈ Xs, Y ∈ nMinus μ := fun Y h => hXs Y (List.mem_cons_of_mem _ h)
    have ih := word_GF Xs hXs' ξ hξ hwt
    simp only [opWord] at ih
    simp only [opWord, List.map_cons, List.prod_cons, List.length_cons]
    rw [← Matrix.mulVec_mulVec]
    exact span_GF_inv X hX _ ih

lemma Fk_le_GF {μ : Fin D → ℝ} {lam : Fin D → ℕ} (k : ℕ) :
    Fk μ lam k ≤ Submodule.span ℂ (GF μ lam k) := by
  unfold Fk
  rw [Submodule.span_le]
  rintro _ ⟨Xs, ξ, hlen, hXs, hξ, rfl⟩
  have hξ' : ξ ∈ Submodule.span ℂ {u | u ∈ Elam μ lam ∧ ∃ wt, IsWeightVec lam wt u} := by
    rw [Elam_span_weight]
    exact hξ
  have key : {u | u ∈ Elam μ lam ∧ ∃ wt, IsWeightVec lam wt u} ⊆
      ((Submodule.span ℂ (GF μ lam k)).comap (Matrix.mulVecLin (opWord lam Xs)) : Set _) := by
    rintro w ⟨hwE, hwW⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply]
    exact Submodule.span_mono (GF_mono hlen) (word_GF Xs hXs w hwE hwW)
  exact (Submodule.span_le.mpr key) hξ'

lemma Fk_span_weight {μ : Fin D → ℝ} {lam : Fin D → ℕ} (k : ℕ) :
    Submodule.span ℂ {u | u ∈ Fk μ lam k ∧ ∃ wt, IsWeightVec lam wt u} = Fk μ lam k := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro u ⟨hu, -⟩
    exact hu
  · refine le_trans (Fk_le_GF k) ?_
    rw [Submodule.span_le]
    rintro g ⟨hgF, wv, hwv, m', p, q, hm, hpq, hg⟩
    by_cases h0 : g = 0
    · rw [h0]
      exact Submodule.zero_mem _
    · apply Submodule.subset_span
      exact ⟨hgF, _, (isWeightVec_iff _ g).mpr ⟨h0, hg⟩⟩

lemma Wt_Fk_form {μ : Fin D → ℝ} {lam : Fin D → ℕ} (k : ℕ) (wt : Fin D → ℝ)
    (hwt : wt ∈ Wt lam (Fk μ lam k)) :
    ∃ wv ∈ Wt lam (Elam μ lam), ∃ (m : ℕ) (p q : Fin m → Fin D), m ≤ k ∧
      (∀ j, μ (p j) < μ (q j)) ∧ wt = wv + ∑ j, (Pi.single (p j) 1 - Pi.single (q j) 1) := by
  obtain ⟨u, huF, hW⟩ := hwt
  rw [isWeightVec_iff] at hW
  obtain ⟨hne, hWS⟩ := hW
  by_contra hform
  apply hne
  have hker : GF μ lam k ⊆ (LinearMap.ker (projW (lam := lam) wt) : Set _) := by
    rintro g ⟨-, wv, hwv, m', p, q, hm, hpq, hg⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    apply projW_other wt _ _ g hg
    intro e
    exact hform ⟨wv, hwv, m', p, q, hm, hpq, e.symm⟩
  have h1 : u ∈ LinearMap.ker (projW (lam := lam) wt) :=
    (Submodule.span_le.mpr hker) (Fk_le_GF k huF)
  rw [LinearMap.mem_ker, projW_self wt u hWS] at h1
  exact h1

lemma inner_shift {μ : Fin D → ℝ} {m : ℕ} (p q : Fin m → Fin D) (i : Fin D) :
    ∑ j ∈ Finset.univ.filter (fun j => μ j = μ i),
      ((∑ t, (Pi.single (p t) (1:ℝ) - Pi.single (q t) 1) : Fin D → ℝ)) j =
        ∑ t, ((if μ (p t) = μ i then (1:ℝ) else 0) - (if μ (q t) = μ i then 1 else 0)) := by
  simp only [Finset.sum_apply, Pi.sub_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.sum_pi_single']
  simp

lemma block_bound {μ : Fin D → ℝ} {lam : Fin D → ℕ} {m k : ℕ} (hm : m ≤ k) (wv : Fin D → ℝ)
    (hwv : ∀ i, ∑ j ∈ Finset.univ.filter (fun j => μ j = μ i), wv j = blockTotal μ lam i)
    (p q : Fin m → Fin D) (i : Fin D) :
    |∑ j ∈ Finset.univ.filter (fun j => μ j = μ i),
      (wv + ∑ t, (Pi.single (p t) (1:ℝ) - Pi.single (q t) 1)) j - blockTotal μ lam i| ≤ k := by
  have e : ∑ j ∈ Finset.univ.filter (fun j => μ j = μ i),
      (wv + ∑ t, (Pi.single (p t) (1:ℝ) - Pi.single (q t) 1)) j =
        ∑ j ∈ Finset.univ.filter (fun j => μ j = μ i), wv j +
          ∑ j ∈ Finset.univ.filter (fun j => μ j = μ i),
            ((∑ t, (Pi.single (p t) (1:ℝ) - Pi.single (q t) 1) : Fin D → ℝ)) j := by
    simp only [Pi.add_apply]
    exact Finset.sum_add_distrib
  rw [e, hwv i, inner_shift, add_sub_cancel_left]
  calc |∑ t, ((if μ (p t) = μ i then (1:ℝ) else 0) - (if μ (q t) = μ i then 1 else 0))|
      ≤ ∑ t : Fin m, |((if μ (p t) = μ i then (1:ℝ) else 0) - (if μ (q t) = μ i then 1 else 0))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t : Fin m, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro t _
        split_ifs <;> norm_num
    _ = m := by simp
    _ ≤ k := by exact_mod_cast hm

end J5Aux

theorem solution {D : ℕ} (μ : Fin D → ℝ) (hμ : Antitone μ) (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1) {n : ℕ} (lam : Fin D → ℕ) (hlam : lam ∈ OneHalfDeFinetti.Par n D) (k : ℕ) :
    (Submodule.span ℂ {u | u ∈ Elam μ lam ∧ ∃ wt, IsWeightVec lam wt u} = Elam μ lam ∧
      ∀ wt' ∈ Wt lam (Elam μ lam),
        (∃ (l : ℕ) (p q : Fin l → Fin D), (∀ j, μ (p j) = μ (q j)) ∧
          wt' = (fun i => (lam i : ℝ)) + ∑ j, (Pi.single (p j) 1 - Pi.single (q j) 1)) ∧
        ∀ i, ∑ j ∈ Finset.univ.filter (fun j => μ j = μ i), wt' j = blockTotal μ lam i) ∧
    (Submodule.span ℂ {u | u ∈ Fk μ lam k ∧ ∃ wt, IsWeightVec lam wt u} = Fk μ lam k ∧
      ∀ wt ∈ Wt lam (Fk μ lam k),
        (∃ wt' ∈ Wt lam (Elam μ lam), ∃ (m : ℕ) (p q : Fin m → Fin D), m ≤ k ∧
          (∀ j, μ (p j) < μ (q j)) ∧ wt = wt' + ∑ j, (Pi.single (p j) 1 - Pi.single (q j) 1)) ∧
        ∀ i, |∑ j ∈ Finset.univ.filter (fun j => μ j = μ i), wt j - blockTotal μ lam i| ≤ k) := by 
  refine ⟨⟨J5Aux.Elam_span_weight, fun wt' hwt' => ?_⟩, ⟨J5Aux.Fk_span_weight k, fun wt hwt => ?_⟩⟩
  · obtain ⟨l, p, q, hpq, rfl⟩ := J5Aux.Wt_Elam_form wt' hwt'
    exact ⟨⟨l, p, q, hpq, rfl⟩, fun i => J5Aux.block_sum_form p q hpq i⟩
  · obtain ⟨wv, hwv, m, p, q, hm, hpq, rfl⟩ := J5Aux.Wt_Fk_form k wt hwt
    refine ⟨⟨wv, hwv, m, p, q, hm, hpq, rfl⟩, fun i => ?_⟩
    obtain ⟨l, p', q', hpq', rfl⟩ := J5Aux.Wt_Elam_form wv hwv
    exact J5Aux.block_bound hm _ (fun i => J5Aux.block_sum_form p' q' hpq' i) p q i
