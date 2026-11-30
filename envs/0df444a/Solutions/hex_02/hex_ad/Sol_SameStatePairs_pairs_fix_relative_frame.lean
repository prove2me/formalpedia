-- Prove2me | solution 1 for SameStatePairs.pairs_fix_relative_frame
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:08:05.829419+00:00
-- url     : https://prove2.me/submissions/45c7ade2-1dfa-4839-8afd-12fb9edffbcd

import Mathlib
import Definitions.hex_6e.hex_de.Def_SameStatePairs_Basic

open Matrix

namespace SameStatePairs

theorem _root_.solution {m k : ℕ} (x y : Fin m → Fin k → ℝ)
    (Q : Matrix.orthogonalGroup (Fin k) ℝ) (hy : ∀ i, y i = rot Q (x i)) :
    ((Matrix.of x).rank = k →
      ∀ R : Matrix.orthogonalGroup (Fin k) ℝ,
        (∀ R' : Matrix.orthogonalGroup (Fin k) ℝ, procrustesObj x y R ≤ procrustesObj x y R') ↔
          R = Q) ∧
    ((Matrix.of x).rank < k →
      ∀ U : Matrix.orthogonalGroup (Fin k) ℝ,
        Submodule.span ℝ ((fun j : Fin k => fun i => (U : Matrix (Fin k) (Fin k) ℝ) i j) ''
            {j | j.val < (Matrix.of x).rank}) = Submodule.span ℝ (Set.range x) →
        pairSolutions x y = {R : Matrix.orthogonalGroup (Fin k) ℝ | ∃ S : Matrix.orthogonalGroup (Fin (k - (Matrix.of x).rank)) ℝ,
          (R : Matrix (Fin k) (Fin k) ℝ) = (Q : Matrix (Fin k) (Fin k) ℝ) *
            (U : Matrix (Fin k) (Fin k) ℝ) *
              blockEmbed (Matrix.of x).rank (S : Matrix _ _ ℝ) *
                (U : Matrix (Fin k) (Fin k) ℝ)ᵀ}) ∧
    ((Matrix.of x).rank + 1 = k →
      (pairSolutions x y).ncard = 2 ∧
      ∀ R ∈ pairSolutions x y, R ≠ Q →
        ((Q : Matrix (Fin k) (Fin k) ℝ)ᵀ * (R : Matrix (Fin k) (Fin k) ℝ)).det = -1) := by
  classical
  have nn (R : Matrix.orthogonalGroup (Fin k) ℝ) : 0 ≤ procrustesObj x y R :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have zQ : procrustesObj x y Q = 0 := by simp [procrustesObj, hy, sqNorm]
  have zero (R : Matrix.orthogonalGroup (Fin k) ℝ) (h : procrustesObj x y R = 0) :
      ∀ i, rot R (x i) = y i := by
    intro i
    funext j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => show 0 ≤ sqNorm (y a - rot R (x a)) from
        Finset.sum_nonneg fun b _ => sq_nonneg _)).mp h i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ => sq_nonneg ((y i - rot R (x i)) b))).mp hi j (Finset.mem_univ j)
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hj)).symm
  have onSpan (R : Matrix.orthogonalGroup (Fin k) ℝ) :
      R ∈ pairSolutions x y ↔ Set.EqOn (Matrix.toLin' R.val) (Matrix.toLin' Q.val)
        (Submodule.span ℝ (Set.range x)) := by
    constructor
    · intro h
      apply LinearMap.eqOn_span'
      rintro _ ⟨i, rfl⟩
      exact (h i).trans (hy i)
    · intro h i
      exact (h (Submodule.subset_span ⟨i, rfl⟩)).trans (hy i).symm
  have adapted (R U : Matrix.orthogonalGroup (Fin k) ℝ)
      (hU : Submodule.span ℝ (U.val.col '' {j | j.val < (Matrix.of x).rank}) =
        Submodule.span ℝ (Set.range x)) :
      R ∈ pairSolutions x y ↔ ∀ j : Fin k, j.val < (Matrix.of x).rank →
        rot R (U.val.col j) = rot Q (U.val.col j) := by
    rw [onSpan, ← hU, LinearMap.eqOn_span_iff]
    constructor
    · intro h j hj
      exact h ⟨j, hj, rfl⟩
    · rintro h _ ⟨j, hj, rfl⟩
      exact h j hj
  have blockSol (U R : Matrix.orthogonalGroup (Fin k) ℝ)
      (hU : Submodule.span ℝ (U.val.col '' {j | j.val < (Matrix.of x).rank}) =
        Submodule.span ℝ (Set.range x))
      (S : Matrix.orthogonalGroup (Fin (k - (Matrix.of x).rank)) ℝ)
      (hR : R.val = Q.val * U.val * blockEmbed (Matrix.of x).rank S.val * U.valᵀ) :
      R ∈ pairSolutions x y := by
    apply (adapted R U hU).mpr
    intro j hj
    let D : Matrix (Fin k) (Fin k) ℝ := blockEmbed (Matrix.of x).rank S.val
    have hcol : D.col j = (1 : Matrix (Fin k) (Fin k) ℝ).col j := by
      funext i
      simp [D, Matrix.col, blockEmbed, not_le.mpr hj, Matrix.one_apply]
    have hRU : R.val * U.val = Q.val * U.val * D := by
      rw [hR, Matrix.mul_assoc (_ * _ * _) U.valᵀ, (Matrix.mem_orthogonalGroup_iff' _ _).mp U.2,
        Matrix.mul_one]
    change (R.val * U.val).col j = (Q.val * U.val).col j
    rw [hRU]
    change (Q.val * U.val) *ᵥ D.col j = _
    rw [hcol]
    change ((Q.val * U.val) * 1).col j = _
    rw [Matrix.mul_one]
  have classify (r : ℕ) (hr : r ≤ k) (C : Matrix.orthogonalGroup (Fin k) ℝ)
      (hc : ∀ j : Fin k, j.val < r → C.val.col j = (1 : Matrix (Fin k) (Fin k) ℝ).col j) :
      ∃ S : Matrix.orthogonalGroup (Fin (k-r)) ℝ, C.val = blockEmbed r S.val := by
    let tail (j : Fin (k-r)) : Fin k := ⟨r + j.val, by have := j.isLt; omega⟩
    have tj : Function.Injective tail := fun i j h => Fin.ext (by
      have := congrArg Fin.val h
      simpa [tail] using this)
    have cell (i j : Fin k) (hj : j.val < r) :
        C.val i j = if i = j then 1 else 0 := by
      simpa [Matrix.col, Matrix.one_apply] using congrFun (hc j hj) i
    have row (i j : Fin k) (hi : i.val < r) :
        C.val i j = if i = j then 1 else 0 := by
      have inv := (Matrix.mem_orthogonalGroup_iff' _ _).1 C.2
      have h : C.valᵀ *ᵥ C.val.col i = (1 : Matrix (Fin k) (Fin k) ℝ).col i :=
        congrArg (fun A : Matrix (Fin k) (Fin k) ℝ => A.col i) inv
      rw [hc i hi] at h
      change (C.valᵀ * 1).col i = _ at h
      rw [Matrix.mul_one] at h
      simpa [Matrix.col, Matrix.one_apply, eq_comm] using congrFun h j
    let S : Matrix (Fin (k-r)) (Fin (k-r)) ℝ := C.val.submatrix tail tail
    have ort : S * Sᵀ = 1 := by
      ext i j
      let f : Fin k → ℝ := fun l => C.val (tail i) l * C.val (tail j) l
      have htot : ∑ l, f l = if i = j then 1 else 0 := by
        have hh := congrArg (fun A : Matrix (Fin k) (Fin k) ℝ => A (tail i) (tail j))
          ((Matrix.mem_orthogonalGroup_iff _ _).1 C.2)
        simpa [f, Matrix.mul_apply, Matrix.one_apply, tj.eq_iff] using hh
      have eqk : r + (k-r) = k := by omega
      rw [← Fin.sum_congr' f eqk, Fin.sum_univ_add] at htot
      have zeros (a : Fin r) : f ((a.castAdd (k-r)).cast eqk) = 0 := by
        have hlt : ((a.castAdd (k-r)).cast eqk).val < r := a.isLt
        have hne : tail i ≠ ((a.castAdd (k-r)).cast eqk) := by
          intro he
          have hv := congrArg Fin.val he
          simp [tail] at hv
          omega
        simp [f, cell _ _ hlt, hne]
      simp only [zeros, Finset.sum_const_zero, zero_add] at htot
      rw [Matrix.one_apply]
      exact htot
    refine ⟨⟨S, (Matrix.mem_orthogonalGroup_iff _ _).2 ort⟩, ?_⟩
    ext i j
    by_cases hi : r ≤ i.val
    · by_cases hj : r ≤ j.val
      · simp only [blockEmbed, hi, hj, and_self, dite_true]
        change C.val i j = C.val (tail _) (tail _)
        have lift (t : Fin k) (ht : r ≤ t.val) : tail ⟨t.val-r, by have := t.isLt; omega⟩ = t := by
          apply Fin.ext
          dsimp [tail]
          omega
        rw [lift i hi, lift j hj]
      · simpa [blockEmbed, hj] using cell i j (by omega)
    · simpa [blockEmbed, hi] using row i j (by omega)
  have frame : ∃ U : Matrix.orthogonalGroup (Fin k) ℝ,
      Submodule.span ℝ (U.val.col '' {j | j.val < (Matrix.of x).rank}) =
        Submodule.span ℝ (Set.range x) := by
    let r := (Matrix.of x).rank
    have hr : r ≤ k := by simpa [r] using (Matrix.of x).rank_le_card_width
    let V := Submodule.span ℝ (Set.range x)
    let E := (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm
    let W := V.map E.toLinearMap
    let e : V ≃ₗ[ℝ] W := E.ofSubmodules V W rfl
    have dV : Module.finrank ℝ V = r := (Matrix.rank_eq_finrank_span_row _).symm
    let b := (stdOrthonormalBasis ℝ W).reindex (finCongr (e.finrank_eq.symm.trans dV))
    let c := b.toBasis.map e.symm
    let s : Set (Fin k) := {j | j.val < r}
    let v (j : Fin k) : EuclideanSpace ℝ (Fin k) :=
      if hj : j.val < r then (b ⟨j.val, hj⟩).val else 0
    have hv : Orthonormal ℝ (s.domRestrict v) := by
      rw [orthonormal_iff_ite]
      intro i j
      have hi : i.val.val < r := i.property
      have hj : j.val.val < r := j.property
      simp only [Set.domRestrict, v, dif_pos hi, dif_pos hj]
      rw [← Submodule.coe_inner, b.inner_eq_ite]
      have he : (⟨i.val.val, i.property⟩ : Fin r) = ⟨j.val.val, j.property⟩ ↔ i = j := by
        constructor
        · intro h
          exact Subtype.ext (Fin.ext (congrArg (fun t : Fin r => t.val) h))
        · rintro rfl; rfl
      simp only [he]
    obtain ⟨a, ha⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
      (by simp [finrank_euclideanSpace])
    let A : Matrix (Fin k) (Fin k) ℝ := fun i j => a j i
    have orth : Aᵀ * A = 1 := by
      ext i j
      rw [Matrix.one_apply, ← a.inner_eq_ite i j, PiLp.inner_apply, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro l _
      change a i l * a j l = inner ℝ (a i l) (a j l)
      simp [mul_comm]
    let U : Matrix.orthogonalGroup (Fin k) ℝ := ⟨A, (Matrix.mem_orthogonalGroup_iff' _ _).2 orth⟩
    refine ⟨U, ?_⟩
    have col (j : Fin k) (hj : j.val < r) : U.val.col j = (c ⟨j.val, hj⟩).val := by
      funext i
      change a j i = _
      rw [ha j hj]
      simp only [v, dif_pos hj]
      rfl
    have image : U.val.col '' s = Set.range (fun t : Fin r => (c t).val) := by
      ext v
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨_, (col j hj).symm⟩
      · rintro ⟨t, rfl⟩
        let j : Fin k := ⟨t.val, lt_of_lt_of_le t.isLt hr⟩
        exact ⟨j, t.isLt, col j t.isLt⟩
    change Submodule.span ℝ (U.val.col '' s) = V
    rw [image]
    exact (Submodule.span_range_subtype_eq_top_iff V (fun i => (c i).property)).mp c.span_eq
  constructor
  · intro hr R
    constructor
    · intro h
      have he := zero R (le_antisymm ((h Q).trans_eq zQ) (nn R))
      have span : Submodule.span ℝ (Set.range x) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [Matrix.rank_eq_finrank_span_row] at hr
        rw [Module.finrank_pi, Fintype.card_fin]
        exact hr
      apply Subtype.ext
      apply Matrix.toLin'.injective
      exact LinearMap.ext_on_range span fun i => (he i).trans (hy i)
    · rintro rfl R'
      rw [zQ]
      exact nn R'
  · let r := (Matrix.of x).rank
    have desc (hr : r < k) (U : Matrix.orthogonalGroup (Fin k) ℝ)
        (hU : Submodule.span ℝ (U.val.col '' {j | j.val < r}) = Submodule.span ℝ (Set.range x)) :
        pairSolutions x y = {R | ∃ S : Matrix.orthogonalGroup (Fin (k-r)) ℝ,
          R.val = Q.val * U.val * blockEmbed r S.val * U.valᵀ} := by
      ext R
      constructor
      · intro hR
        have acts := (adapted R U hU).mp hR
        let P := Q * U
        let Pt : Matrix.orthogonalGroup (Fin k) ℝ := ⟨P.valᵀ,
          (Matrix.mem_orthogonalGroup_iff _ _).2 (by simpa only [Matrix.transpose_transpose] using ((Matrix.mem_orthogonalGroup_iff' _ _).1 P.2))⟩
        let C := Pt * (R * U)
        have fixed (j : Fin k) (hj : j.val < (Matrix.of x).rank) :
            C.val.col j = (1 : Matrix (Fin k) (Fin k) ℝ).col j := by
          have hh : (R.val * U.val).col j = P.val.col j := acts j hj
          change P.valᵀ *ᵥ (R.val * U.val).col j = _
          rw [hh]
          change (P.valᵀ * P.val).col j = _
          rw [(Matrix.mem_orthogonalGroup_iff' _ _).1 P.2]
        obtain ⟨S, hS⟩ := classify _ hr.le C fixed
        refine ⟨S, ?_⟩
        rw [← hS]
        change R.val = P.val * (P.valᵀ * (R.val * U.val)) * U.valᵀ
        rw [← Matrix.mul_assoc P.val, (Matrix.mem_orthogonalGroup_iff _ _).1 P.2,
          Matrix.one_mul, Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff _ _).1 U.2,
          Matrix.mul_one]
      · rintro ⟨S, hR⟩
        exact blockSol U R hU S hR
    refine ⟨desc, ?_⟩
    intro hk
    change r + 1 = k at hk
    obtain ⟨U, hU⟩ := frame
    have hdesc := desc (by omega) U hU
    let l : Fin k := ⟨r, by omega⟩
    let d (i : Fin k) : ℝ := if i = l then -1 else 1
    let D := Matrix.diagonal d
    have orth : D * Dᵀ = 1 := by
      ext i j
      by_cases he : i = j
      · subst j
        by_cases hl : i = l <;> simp [D, d, Matrix.diagonal_mul, hl]
      · simp [D, Matrix.diagonal_mul, Matrix.diagonal_apply, Matrix.one_apply, he]
    let N : Matrix.orthogonalGroup (Fin k) ℝ := ⟨D, (Matrix.mem_orthogonalGroup_iff _ _).2 orth⟩
    let Ut : Matrix.orthogonalGroup (Fin k) ℝ := ⟨U.valᵀ, (Matrix.mem_orthogonalGroup_iff _ _).2
      (by simpa using (Matrix.mem_orthogonalGroup_iff' _ _).1 U.2)⟩
    let Rm := Q * U * N * Ut
    have detD : D.det = -1 := by
      rw [Matrix.det_diagonal]
      calc
        ∏ i, d i = d l := Finset.prod_eq_single l (fun b _ hb => by simp [d, hb]) (by simp)
        _ = -1 := by simp [d]
    have invU := (Matrix.mem_orthogonalGroup_iff _ _).1 U.2
    have invQ := (Matrix.mem_orthogonalGroup_iff' _ _).1 Q.2
    have detR : (Q.valᵀ * Rm.val).det = -1 := by
      change (Q.valᵀ * (Q.val * U.val * D * U.valᵀ)).det = -1
      have du := congrArg Matrix.det invU
      simp only [Matrix.det_mul, Matrix.det_one, Matrix.det_transpose] at du
      have dq := congrArg Matrix.det invQ
      simp only [Matrix.det_mul, Matrix.det_one, Matrix.det_transpose] at dq
      simp only [Matrix.det_mul, Matrix.det_transpose, detD]
      linear_combination -(U.val.det * U.val.det) * dq - du
    have neq : Q ≠ Rm := by
      intro h
      rw [← h, invQ, Matrix.det_one] at detR
      norm_num at detR
    have sign {n : ℕ} (hn : n = 1) (S : Matrix.orthogonalGroup (Fin n) ℝ) :
        S.val = 1 ∨ S.val = -1 := by
      subst n
      have hs := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℝ => A 0 0)
        ((Matrix.mem_orthogonalGroup_iff _ _).1 S.2)
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, Matrix.one_apply_eq] at hs
      have alt : S.val 0 0 = 1 ∨ S.val 0 0 = -1 := by
        apply eq_or_eq_neg_of_sq_eq_sq
        nlinarith
      rcases alt with hp | hn
      · left; ext i j; fin_cases i; fin_cases j; simpa using hp
      · right; ext i j; fin_cases i; fin_cases j; simpa using hn
    have plus : blockEmbed (k := k) r 1 = 1 := by
      ext i j
      by_cases he : i = j
      · subst j
        simp [blockEmbed, Matrix.one_apply]
      · have aux (h : r ≤ i.val ∧ r ≤ j.val) : False := by
          apply he; apply Fin.ext; have := i.isLt; have := j.isLt; omega
        rw [blockEmbed, dif_neg aux, if_neg he, Matrix.one_apply, if_neg he]
    have minus : blockEmbed (k := k) r (-1) = D := by
      ext i j
      by_cases he : i = j
      · subst j
        by_cases h : i = l
        · subst i; simp [blockEmbed, D, d, l]
        · have hi : i.val < r := by
            by_contra! hh
            apply h; apply Fin.ext; change i.val = r; have := i.isLt; omega
          simp [blockEmbed, D, d, h, not_le.mpr hi]
      · have aux (h : r ≤ i.val ∧ r ≤ j.val) : False := by
          apply he; apply Fin.ext; have := i.isLt; have := j.isLt; omega
        rw [blockEmbed, dif_neg aux, if_neg he]
        simp [D, Matrix.diagonal_apply, he]
    have sol : pairSolutions x y = {Q, Rm} := by
      ext R
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro h
        rw [hdesc] at h
        obtain ⟨S, eqR⟩ := h
        rcases sign (by omega) S with hs | hs
        · left
          apply Subtype.ext
          rw [eqR, hs, plus, Matrix.mul_one, Matrix.mul_assoc, invU, Matrix.mul_one]
        · right
          apply Subtype.ext
          rw [eqR, hs, minus]
          rfl
      · rintro (rfl | rfl)
        · exact fun i => (hy i).symm
        · rw [hdesc]
          refine ⟨-1, ?_⟩
          change Rm.val = Q.val * U.val * blockEmbed r (-1) * U.valᵀ
          rw [minus]
          rfl
    rw [sol]
    refine ⟨Set.ncard_pair neq, ?_⟩
    intro R h hne
    rcases Set.mem_insert_iff.mp h with h | h
    · exact (hne h).elim
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact detR

end SameStatePairs
