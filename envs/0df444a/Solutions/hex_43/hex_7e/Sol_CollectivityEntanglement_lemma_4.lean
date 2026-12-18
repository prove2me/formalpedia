-- Prove2me | solution 1 for CollectivityEntanglement.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:46:00.753788+00:00
-- url     : https://prove2.me/submissions/a879f4d8-d9e0-4ae6-b25b-709f28ebb60b

import Mathlib
import Definitions.hex_c5.hex_93.Def_CollectivityEntanglement_Deviation

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder MatrixOrder

namespace CollectivityEntanglement

open Classical

section OpAlg

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {dims : ι → ℕ}

lemma prodOp_mul (A B : (i : ι) → Matrix (Fin (dims i)) (Fin (dims i)) ℂ) :
    prodOp A * prodOp B = prodOp (dims := dims) (fun i => A i * B i) := by
  ext x y
  simp only [prodOp, Matrix.mul_apply]
  rw [show (∑ z : Cfg dims, (∏ i, A i (x i) (z i)) * ∏ i, B i (z i) (y i)) =
      ∑ z : Cfg dims, ∏ i, (A i (x i) (z i) * B i (z i) (y i)) by
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [Finset.prod_mul_distrib]]
  rw [← Fintype.prod_sum (fun i c => A i (x i) c * B i c (y i))]

lemma prodOp_conjTranspose (A : (i : ι) → Matrix (Fin (dims i)) (Fin (dims i)) ℂ) :
    (prodOp A)ᴴ = prodOp (dims := dims) (fun i => (A i)ᴴ) := by
  ext x y
  simp [prodOp, Matrix.conjTranspose_apply]

lemma prodOp_eq_zero (A : (i : ι) → Matrix (Fin (dims i)) (Fin (dims i)) ℂ) (k : ι)
    (hk : A k = 0) : prodOp (dims := dims) A = 0 := by
  ext x y
  simp only [prodOp, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hk]; rfl)

lemma siteOp_eq_prodOp (i : ι) (u : Matrix (Fin (dims i)) (Fin (dims i)) ℂ) :
    siteOp i u = prodOp (dims := dims)
      (Function.update (fun k => (1 : Matrix (Fin (dims k)) (Fin (dims k)) ℂ)) i u) := by
  ext x y
  simp only [siteOp, prodOp]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  have hrest : ∏ k ∈ Finset.univ.erase i,
      Function.update (fun k => (1 : Matrix (Fin (dims k)) (Fin (dims k)) ℂ)) i u k (x k) (y k) =
      if (∀ j, j ≠ i → x j = y j) then 1 else 0 := by
    have e : ∀ k ∈ Finset.univ.erase i,
        Function.update (fun k => (1 : Matrix (Fin (dims k)) (Fin (dims k)) ℂ)) i u k (x k) (y k) =
        if x k = y k then 1 else 0 := by
      intro k hk
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk), Matrix.one_apply]
    rw [Finset.prod_congr rfl e, Finset.prod_ite_zero]
    simp only [Finset.prod_const_one, Finset.mem_erase, Finset.mem_univ, and_true]
  rw [hrest]
  split_ifs <;> simp

end OpAlg

section Sector

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {dims : ι → ℕ}

lemma inner_self_unit {m : ℕ} (e : Fin m → ℂ) (he : vnorm e = 1) : ∑ a, star (e a) * e a = 1 := by
  have h : ∑ a, Complex.normSq (e a) = 1 := by
    have := he
    unfold vnorm at this
    have h0 : 0 ≤ ∑ a, Complex.normSq (e a) := Finset.sum_nonneg (fun a _ => Complex.normSq_nonneg _)
    have := (Real.sqrt_eq_one).mp this
    exact this
  have : ∑ a, star (e a) * e a = ((∑ a, Complex.normSq (e a) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Complex.normSq_eq_conj_mul_self]; rfl
  rw [this, h]; simp

lemma Ploc_mul_self {m : ℕ} (e : Fin m → ℂ) (he : vnorm e = 1) : Ploc e * Ploc e = Ploc e := by
  ext a b
  simp only [Ploc, ketbra, Matrix.mul_apply]
  have h1 := inner_self_unit e he
  calc ∑ c, e a * star (e c) * (e c * star (e b))
      = e a * (∑ c, star (e c) * e c) * star (e b) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun c _ => ?_); ring
    _ = e a * star (e b) := by rw [h1, mul_one]

lemma Qloc_mul_self {m : ℕ} (e : Fin m → ℂ) (he : vnorm e = 1) : Qloc e * Qloc e = Qloc e := by
  unfold Qloc
  rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Ploc_mul_self e he]
  abel

lemma Qloc_mul_Ploc {m : ℕ} (e : Fin m → ℂ) (he : vnorm e = 1) : Qloc e * Ploc e = 0 := by
  unfold Qloc
  rw [sub_mul, Matrix.one_mul, Ploc_mul_self e he, sub_self]

lemma Ploc_mul_Qloc {m : ℕ} (e : Fin m → ℂ) (he : vnorm e = 1) : Ploc e * Qloc e = 0 := by
  unfold Qloc
  rw [mul_sub, Matrix.mul_one, Ploc_mul_self e he, sub_self]

lemma Ploc_herm {m : ℕ} (e : Fin m → ℂ) : (Ploc e)ᴴ = Ploc e := by
  ext a b
  simp [Ploc, ketbra, Matrix.conjTranspose_apply, mul_comm]

lemma Qloc_herm {m : ℕ} (e : Fin m → ℂ) : (Qloc e)ᴴ = Qloc e := by
  unfold Qloc
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Ploc_herm]

/-- the local factors of a sector projection -/
def secF (e : RefVecs dims) (X S : Finset ι) (i : ι) : Matrix (Fin (dims i)) (Fin (dims i)) ℂ :=
  if i ∈ S then Qloc (e i) else if i ∈ X then Ploc (e i) else 1

lemma sectorProj_eq (e : RefVecs dims) (X S : Finset ι) :
    sectorProj e X S = prodOp (secF e X S) := rfl

lemma secF_mul_self (e : RefVecs dims) (he : e.IsUnit) (X S : Finset ι) (i : ι) :
    secF e X S i * secF e X S i = secF e X S i := by
  unfold secF
  split_ifs
  · exact Qloc_mul_self _ (he i)
  · exact Ploc_mul_self _ (he i)
  · exact Matrix.one_mul 1

lemma sectorProj_mul_self (e : RefVecs dims) (he : e.IsUnit) (X S : Finset ι) :
    sectorProj e X S * sectorProj e X S = sectorProj e X S := by
  rw [sectorProj_eq, prodOp_mul]
  congr 1
  funext i
  exact secF_mul_self e he X S i

lemma sectorProj_herm (e : RefVecs dims) (X S : Finset ι) :
    (sectorProj e X S)ᴴ = sectorProj e X S := by
  rw [sectorProj_eq, prodOp_conjTranspose]
  congr 1
  funext i
  unfold secF
  split_ifs
  · exact Qloc_herm _
  · exact Ploc_herm _
  · exact Matrix.conjTranspose_one

lemma sectorProj_mul_ne (e : RefVecs dims) (he : e.IsUnit) (X S T : Finset ι) (hS : S ⊆ X)
    (hT : T ⊆ X) (hne : T ≠ S) : sectorProj e X T * sectorProj e X S = 0 := by
  rw [sectorProj_eq, sectorProj_eq, prodOp_mul]
  have : ∃ k, (k ∈ T ∧ k ∉ S) ∨ (k ∈ S ∧ k ∉ T) := by
    by_contra h
    push Not at h
    apply hne
    ext k
    constructor
    · intro hk; exact (h k).1 hk
    · intro hk; exact (h k).2 hk
  obtain ⟨k, hk⟩ := this
  apply prodOp_eq_zero _ k
  unfold secF
  rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos h1, if_neg h2, if_pos (hT h1)]
    exact Qloc_mul_Ploc _ (he k)
  · rw [if_neg h2, if_pos (hS h1), if_pos h1]
    exact Ploc_mul_Qloc _ (he k)

lemma Qproj_mul_sector_mem (e : RefVecs dims) (he : e.IsUnit) (X S : Finset ι) (j : ι)
    (hj : j ∈ S) : Qproj e j * sectorProj e X S = sectorProj e X S := by
  rw [Qproj, siteOp_eq_prodOp, sectorProj_eq, prodOp_mul]
  congr 1
  funext k
  by_cases hk : k = j
  · subst hk
    rw [Function.update_self]
    unfold secF
    rw [if_pos hj]
    exact Qloc_mul_self _ (he k)
  · rw [Function.update_of_ne hk, Matrix.one_mul]

lemma Qproj_mul_sector_nmem (e : RefVecs dims) (he : e.IsUnit) (X S : Finset ι) (j : ι)
    (hjX : j ∈ X) (hj : j ∉ S) : Qproj e j * sectorProj e X S = 0 := by
  rw [Qproj, siteOp_eq_prodOp, sectorProj_eq, prodOp_mul]
  apply prodOp_eq_zero _ j
  rw [Function.update_self]
  unfold secF
  rw [if_neg hj, if_pos hjX]
  exact Qloc_mul_Ploc _ (he j)

end Sector

end CollectivityEntanglement


set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder MatrixOrder

namespace CollectivityEntanglement

open Classical

section Norm

open scoped Matrix.Norms.L2Operator

lemma opNorm_eq_norm {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ) :
    opNorm A = ‖A‖ := rfl

lemma opNorm_le_of_psd {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ) (c : ℝ)
    (hc : 0 ≤ c) (hA : A.PosSemidef) (hle : (((c : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - A).PosSemidef) :
    opNorm A ≤ c := by
  rw [opNorm_eq_norm]
  refine (CStarAlgebra.norm_le_iff_le_algebraMap A hc hA.nonneg).mpr ?_
  rw [Algebra.algebraMap_eq_smul_one, Matrix.le_iff]
  have e : (c • (1 : Matrix κ κ ℂ)) = ((c : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) := (Complex.coe_smul c 1).symm
  rw [e]; exact hle

end Norm

section Sector2

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {dims : ι → ℕ}

lemma M_mul_sector (e : RefVecs dims) (he : e.IsUnit) (X S : Finset ι) (hS : S ⊆ X) (w : ι → ℝ) :
    (∑ j ∈ X, ((w j : ℝ) : ℂ) • Qproj e j) * sectorProj e X S =
      ((∑ j ∈ S, w j : ℝ) : ℂ) • sectorProj e X S := by
  rw [Finset.sum_mul]
  have : ∀ j ∈ X, ((w j : ℝ) : ℂ) • Qproj e j * sectorProj e X S =
      if j ∈ S then ((w j : ℝ) : ℂ) • sectorProj e X S else 0 := by
    intro j hj
    rw [Matrix.smul_mul]
    split_ifs with h
    · rw [Qproj_mul_sector_mem e he X S j h]
    · rw [Qproj_mul_sector_nmem e he X S j hj h, smul_zero]
  rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr hS, ← Finset.sum_smul, Complex.ofReal_sum]

lemma piLe_M_piLe (e : RefVecs dims) (he : e.IsUnit) (X : Finset ι) (z : ℕ) (w : ι → ℝ) :
    piLe e X z * (∑ j ∈ X, ((w j : ℝ) : ℂ) • Qproj e j) * piLe e X z =
      ∑ S ∈ X.powerset.filter (fun S => S.card ≤ z),
        ((∑ j ∈ S, w j : ℝ) : ℂ) • sectorProj e X S := by
  unfold piLe
  have hS : ∀ S ∈ X.powerset.filter (fun S => S.card ≤ z), S ⊆ X := fun S hS =>
    Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hM : (∑ j ∈ X, ((w j : ℝ) : ℂ) • Qproj e j) *
      ∑ S ∈ X.powerset.filter (fun S => S.card ≤ z), sectorProj e X S =
      ∑ S ∈ X.powerset.filter (fun S => S.card ≤ z), ((∑ j ∈ S, w j : ℝ) : ℂ) • sectorProj e X S := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun S hS' => M_mul_sector e he X S (hS S hS') w)
  rw [Matrix.mul_assoc, hM, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun T hT => ?_)
  rw [Finset.mul_sum, Finset.sum_eq_single T]
  · rw [Matrix.mul_smul, sectorProj_mul_self e he]
  · intro S hS' hne
    rw [Matrix.mul_smul, sectorProj_mul_ne e he X S T (hS S hS') (hS T hT) (Ne.symm hne), smul_zero]
  · intro hT'; exact absurd hT hT'

lemma proj_psd {κ : Type*} [Fintype κ] (R : Matrix κ κ ℂ) (hh : Rᴴ = R) (hi : R * R = R) :
    R.PosSemidef := by
  have := Matrix.posSemidef_conjTranspose_mul_self R
  rw [hh, hi] at this
  exact this

lemma piLe_sq (e : RefVecs dims) (he : e.IsUnit) (X : Finset ι) (z : ℕ) :
    piLe e X z * piLe e X z = piLe e X z := by
  have hS : ∀ S ∈ X.powerset.filter (fun S => S.card ≤ z), S ⊆ X := fun S hS =>
    Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  unfold piLe
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun T hT => ?_)
  rw [Finset.mul_sum, Finset.sum_eq_single T]
  · rw [sectorProj_mul_self e he]
  · intro S hS' hne
    rw [sectorProj_mul_ne e he X S T (hS S hS') (hS T hT) (Ne.symm hne)]
  · intro hT'; exact absurd hT hT'

lemma piLe_herm (e : RefVecs dims) (X : Finset ι) (z : ℕ) : (piLe e X z)ᴴ = piLe e X z := by
  unfold piLe
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl (fun S _ => sectorProj_herm e X S)

lemma opNorm_sector_sum_le (e : RefVecs dims) (he : e.IsUnit) (X : Finset ι) (z : ℕ)
    (c : Finset ι → ℝ) (cmax : ℝ)
    (hc0 : ∀ S ∈ X.powerset.filter (fun S => S.card ≤ z), 0 ≤ c S)
    (hc1 : ∀ S ∈ X.powerset.filter (fun S => S.card ≤ z), c S ≤ cmax) (hcm : 0 ≤ cmax) :
    opNorm (∑ S ∈ X.powerset.filter (fun S => S.card ≤ z), ((c S : ℝ) : ℂ) • sectorProj e X S) ≤
      cmax := by
  have hPsd : ∀ S, (sectorProj e X S).PosSemidef := fun S =>
    proj_psd _ (sectorProj_herm e X S) (sectorProj_mul_self e he X S)
  apply opNorm_le_of_psd _ cmax hcm
  · refine Matrix.posSemidef_sum _ (fun S hS => (hPsd S).smul ?_)
    exact_mod_cast hc0 S hS
  · have e1 : ((cmax : ℝ) : ℂ) • (1 : Matrix (Cfg dims) (Cfg dims) ℂ) -
        ∑ S ∈ X.powerset.filter (fun S => S.card ≤ z), ((c S : ℝ) : ℂ) • sectorProj e X S =
        ((cmax : ℝ) : ℂ) • (1 - piLe e X z) +
          ∑ S ∈ X.powerset.filter (fun S => S.card ≤ z), ((cmax - c S : ℝ) : ℂ) • sectorProj e X S := by
      unfold piLe
      rw [smul_sub, Finset.smul_sum]
      simp only [Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]
      abel
    rw [e1]
    refine Matrix.PosSemidef.add ?_ ?_
    · refine Matrix.PosSemidef.smul ?_ (by exact_mod_cast hcm)
      refine proj_psd _ ?_ ?_
      · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, piLe_herm]
      · rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, piLe_sq e he]
        abel
    · refine Matrix.posSemidef_sum _ (fun S hS => (hPsd S).smul ?_)
      have := hc1 S hS
      exact_mod_cast (sub_nonneg.mpr this)

end Sector2

end CollectivityEntanglement


set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- signed displacement realizing the coordinate distance -/
def sdisp (bc : BC) (ℓ : ℕ) (a x : Fin ℓ) : ℤ :=
  match bc with
  | BC.open_ => (x : ℤ) - a
  | BC.periodic =>
      if Nat.dist a x ≤ ℓ - Nat.dist a x then (x : ℤ) - a
      else if (x : ℕ) < a then (x : ℤ) + ℓ - a else (x : ℤ) - ℓ - a

lemma sdisp_inj (bc : BC) (ℓ : ℕ) (a : Fin ℓ) : Function.Injective (sdisp bc ℓ a) := by
  intro x y h
  have hx := x.isLt
  have hy := y.isLt
  apply Fin.ext
  cases bc with
  | open_ => simp only [sdisp] at h; omega
  | periodic =>
    simp only [sdisp, Nat.dist] at h
    split_ifs at h <;> omega

lemma sdisp_bound (bc : BC) (ℓ : ℕ) (a x : Fin ℓ) :
    -(coordDist bc ℓ a x : ℤ) ≤ sdisp bc ℓ a x ∧ sdisp bc ℓ a x ≤ coordDist bc ℓ a x ∧
      (sdisp bc ℓ a x = coordDist bc ℓ a x ∨ sdisp bc ℓ a x = -(coordDist bc ℓ a x : ℤ)) := by
  have hx := x.isLt
  have ha := a.isLt
  cases bc with
  | open_ => simp only [sdisp, coordDist, Nat.dist]; omega
  | periodic =>
    simp only [sdisp, coordDist, Nat.dist]
    split_ifs <;> omega

lemma coord_ball_card (bc : BC) (ℓ : ℕ) (a : Fin ℓ) (r : ℕ) :
    (Finset.univ.filter (fun x => coordDist bc ℓ a x ≤ r)).card ≤ 2 * r + 1 := by
  have h := Finset.card_le_card_of_injOn (sdisp bc ℓ a)
    (s := Finset.univ.filter (fun x => coordDist bc ℓ a x ≤ r)) (t := Finset.Icc (-(r : ℤ)) r)
    (by
      intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx
      simp only [Finset.coe_Icc, Set.mem_Icc]
      have := sdisp_bound bc ℓ a x
      omega)
    ((sdisp_inj bc ℓ a).injOn)
  rw [Int.card_Icc] at h
  omega

lemma coord_sphere_card (bc : BC) (ℓ : ℕ) (a : Fin ℓ) (r : ℕ) :
    (Finset.univ.filter (fun x => coordDist bc ℓ a x = r)).card ≤ 2 := by
  have h := Finset.card_le_card_of_injOn (sdisp bc ℓ a)
    (s := Finset.univ.filter (fun x => coordDist bc ℓ a x = r)) (t := {(r : ℤ), -(r : ℤ)})
    (by
      intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      have := sdisp_bound bc ℓ a x
      omega)
    ((sdisp_inj bc ℓ a).injOn)
  exact h.trans (Finset.card_le_two)

lemma coordDist_le_dist (bc : BC) {D ℓ : ℕ} (x y : Site D ℓ) (k : Fin D) :
    coordDist bc ℓ (x k) (y k) ≤ dist bc x y :=
  Finset.single_le_sum (f := fun k => coordDist bc ℓ (x k) (y k)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ k)

lemma coordDist_self (bc : BC) (ℓ : ℕ) (a : Fin ℓ) : coordDist bc ℓ a a = 0 := by
  cases bc <;> simp [coordDist, Nat.dist]

lemma coordDist_le (bc : BC) (ℓ : ℕ) (a b : Fin ℓ) : coordDist bc ℓ a b ≤ ℓ - 1 := by
  have ha := a.isLt
  have hb := b.isLt
  cases bc <;> simp only [coordDist, Nat.dist] <;> omega

lemma dist_pos (bc : BC) {D ℓ : ℕ} (x y : Site D ℓ) (h : x ≠ y) : 1 ≤ dist bc x y := by
  by_contra h'
  push Not at h'
  have h0 : dist bc x y = 0 := by omega
  apply h
  funext k
  have hk := coordDist_le_dist bc x y k
  rw [h0] at hk
  have hk0 : coordDist bc ℓ (x k) (y k) = 0 := by omega
  have hx := (x k).isLt
  have hy := (y k).isLt
  apply Fin.ext
  cases bc <;> simp only [coordDist, Nat.dist] at hk0 <;> omega

lemma dist_le (bc : BC) {D ℓ : ℕ} (x y : Site D ℓ) : dist bc x y ≤ D * (ℓ - 1) := by
  unfold dist
  calc ∑ k, coordDist bc ℓ (x k) (y k) ≤ ∑ _k : Fin D, (ℓ - 1) :=
        Finset.sum_le_sum (fun k _ => coordDist_le bc ℓ (x k) (y k))
    _ = D * (ℓ - 1) := by simp

/-- the ℓ¹ ball is inside the ℓ^∞ ball: `#{j : r_{ij} ≤ r} ≤ (2r+1)^D` -/
lemma ball_card (bc : BC) {D ℓ : ℕ} (i : Site D ℓ) (r : ℕ) :
    (Finset.univ.filter (fun j => dist bc i j ≤ r)).card ≤ (2 * r + 1) ^ D := by
  have hsub : Finset.univ.filter (fun j => dist bc i j ≤ r) ⊆
      Fintype.piFinset (fun k => Finset.univ.filter (fun x => coordDist bc ℓ (i k) x ≤ r)) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [Fintype.mem_piFinset]
    intro k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (coordDist_le_dist bc i j k).trans hj
  calc (Finset.univ.filter (fun j => dist bc i j ≤ r)).card
      ≤ (Fintype.piFinset (fun k => Finset.univ.filter
          (fun x => coordDist bc ℓ (i k) x ≤ r))).card := Finset.card_le_card hsub
    _ = ∏ k, (Finset.univ.filter (fun x => coordDist bc ℓ (i k) x ≤ r)).card :=
        Fintype.card_piFinset _
    _ ≤ ∏ _k : Fin D, (2 * r + 1) := Finset.prod_le_prod' (fun k _ => coord_ball_card bc ℓ (i k) r)
    _ = (2 * r + 1) ^ D := by simp

end CollectivityEntanglement


set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- `Σ_{k<m} (k+1)^{-p} ≤ m^{1-p}/(1-p)` -/
lemma sum_rpow_neg_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ (-p) ≤ (m : ℝ) ^ (1 - p) / (1 - p) := by
  induction m with
  | zero => simp [Real.zero_rpow (by linarith : (1 - p) ≠ 0)]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hq : 0 < 1 - p := by linarith
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    -- concavity: m^{1-p} ≤ (m+1)^{1-p} - (1-p)(m+1)^{-p}
    have key : (m : ℝ) ^ (1 - p) ≤ ((m : ℝ) + 1) ^ (1 - p) - (1 - p) * ((m : ℝ) + 1) ^ (-p) := by
      have hs : -1 ≤ -1 / ((m : ℝ) + 1) := by
        rw [neg_div, neg_le_neg_iff, div_le_one hm1]; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
      have hb := rpow_one_add_le_one_add_mul_self hs (le_of_lt hq) (by linarith : 1 - p ≤ 1)
      have e1 : (1 + -1 / ((m : ℝ) + 1)) = (m : ℝ) / ((m : ℝ) + 1) := by field_simp; ring
      rw [e1, Real.div_rpow (Nat.cast_nonneg m) hm1.le] at hb
      have hpos : 0 < ((m : ℝ) + 1) ^ (1 - p) := Real.rpow_pos_of_pos hm1 _
      have e2 : ((m : ℝ) + 1) ^ (-p) = ((m : ℝ) + 1) ^ (1 - p) / ((m : ℝ) + 1) := by
        rw [show (-p) = (1 - p) - 1 by ring, Real.rpow_sub hm1, Real.rpow_one]
      rw [div_le_iff₀ hpos] at hb
      rw [e2]
      have : ((m : ℝ) + 1) ^ (1 - p) * (1 + (1 - p) * (-1 / ((m : ℝ) + 1))) =
          ((m : ℝ) + 1) ^ (1 - p) - (1 - p) * (((m : ℝ) + 1) ^ (1 - p) / ((m : ℝ) + 1)) := by
        field_simp
        ring
      nlinarith [this]
    push_cast
    calc ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ (-p) + ((m : ℝ) + 1) ^ (-p)
        ≤ (m : ℝ) ^ (1 - p) / (1 - p) + ((m : ℝ) + 1) ^ (-p) := by linarith [ih]
      _ ≤ ((m : ℝ) + 1) ^ (1 - p) / (1 - p) := by
        rw [div_add' _ _ _ hq.ne', div_le_div_iff_of_pos_right hq]
        linarith [key]

/-- the farthest-point induction: `Σ_{j∈S} r_{ij}^{-γ} ≤ 3^γ Σ_{k<|S|} (k+1)^{-γ/D}` -/
lemma sum_dist_rpow_le (bc : BC) {D ℓ : ℕ} (hD : 1 ≤ D) (γ : ℝ) (hγ : 0 ≤ γ) (i : Site D ℓ)
    (S : Finset (Site D ℓ)) (hiS : i ∉ S) :
    ∑ j ∈ S, ((dist bc i j : ℕ) : ℝ) ^ (-γ) ≤
      (3 : ℝ) ^ γ * ∑ k ∈ Finset.range S.card, ((k : ℝ) + 1) ^ (-(γ / D)) := by
  induction S using Finset.induction_on_max_value (f := fun j => dist bc i j) with
  | empty => simp
  | insert a s has hmax ih =>
    have his : i ∉ s := fun h => hiS (Finset.mem_insert_of_mem h)
    have hai : a ≠ i := fun h => hiS (h ▸ Finset.mem_insert_self a s)
    rw [Finset.sum_insert has, Finset.card_insert_of_notMem has, Finset.sum_range_succ, mul_add]
    have hda : 1 ≤ dist bc i a := dist_pos bc i a (Ne.symm hai)
    set da := dist bc i a with hdadef
    -- all of `insert a s` lies in the ball of radius `da`
    have hsub : insert a s ⊆ Finset.univ.filter (fun j => dist bc i j ≤ da) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Finset.mem_insert.mp hj with h | h
      · rw [h]
      · exact hmax j h
    have hcard : s.card + 1 ≤ (2 * da + 1) ^ D := by
      have := (Finset.card_le_card hsub).trans (ball_card bc i da)
      rwa [Finset.card_insert_of_notMem has] at this
    have hcardR : ((s.card : ℝ) + 1) ≤ (3 * (da : ℝ)) ^ D := by
      have h1 : ((s.card + 1 : ℕ) : ℝ) ≤ (((2 * da + 1) ^ D : ℕ) : ℝ) := by exact_mod_cast hcard
      push_cast at h1
      have h2 : (2 * (da : ℝ) + 1) ^ D ≤ (3 * (da : ℝ)) ^ D := by
        apply pow_le_pow_left₀ (by positivity)
        have : (1 : ℝ) ≤ da := by exact_mod_cast hda
        linarith
      linarith
    have hdaR : (1 : ℝ) ≤ (da : ℝ) := by exact_mod_cast hda
    have hterm : ((da : ℕ) : ℝ) ^ (-γ) ≤ (3 : ℝ) ^ γ * ((s.card : ℝ) + 1) ^ (-(γ / D)) := by
      have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
      have hpow : ((s.card : ℝ) + 1) ^ (γ / D) ≤ (3 * (da : ℝ)) ^ γ := by
        have := Real.rpow_le_rpow (by positivity) hcardR (div_nonneg hγ hDpos.le)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_div_cancel₀ _ hDpos.ne'] at this
        exact this
      have hpos1 : 0 < ((s.card : ℝ) + 1) ^ (γ / D) := Real.rpow_pos_of_pos (by positivity) _
      rw [Real.mul_rpow (by norm_num) (by positivity)] at hpow
      have h3 : 0 < (3 : ℝ) ^ γ := Real.rpow_pos_of_pos (by norm_num) _
      have hda' : 0 < (da : ℝ) ^ γ := Real.rpow_pos_of_pos (by linarith) _
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      calc ((da : ℝ) ^ γ)⁻¹ = (3 : ℝ) ^ γ * ((3 : ℝ) ^ γ * (da : ℝ) ^ γ)⁻¹ := by
            field_simp
        _ ≤ (3 : ℝ) ^ γ * (((s.card : ℝ) + 1) ^ (γ / D))⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ hpos1 hpow) h3.le
    have := ih his
    linarith

end CollectivityEntanglement


set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

lemma rpow_sq' (x a : ℝ) (hx : 0 ≤ x) : (x ^ a) ^ 2 = x ^ (2 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1; push_cast; ring

/-- the scalar bound behind part (i) of Lemma 4 -/
lemma partI_bound (bc : BC) {D ℓ : ℕ} (α : ℝ) (hD : 1 ≤ D) (hα0 : 0 ≤ α) (hαD : α < D)
    (hℓ : 2 ≤ ℓ) (i : Site D ℓ) (S : Finset (Site D ℓ)) (hiS : i ∉ S) (m0 : ℕ) (hS : S.card ≤ m0) :
    ∑ j ∈ S, ((dist bc i j : ℝ) ^ ((D : ℝ) - 2 * α)) ≤
      Cocc1 D α ^ 2 * Fnm D α (nSites D ℓ) m0 ^ 2 := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hℓpos : (0 : ℝ) < ℓ := by have : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
                                 linarith
  have hm0 : (0 : ℝ) ≤ m0 := Nat.cast_nonneg m0
  unfold Cocc1 Fnm
  by_cases hα : α < (D : ℝ) / 2
  · rw [if_pos hα, if_pos hα]
    have hexp : 0 ≤ (D : ℝ) - 2 * α := by linarith
    have hterm : ∀ j ∈ S, ((dist bc i j : ℝ) ^ ((D : ℝ) - 2 * α)) ≤ ((D : ℝ) * ℓ) ^ ((D : ℝ) - 2 * α) := by
      intro j _
      apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ hexp
      have h1 := dist_le bc i j
      have h2 : ((dist bc i j : ℕ) : ℝ) ≤ ((D * (ℓ - 1) : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : ((D * (ℓ - 1) : ℕ) : ℝ) ≤ (D : ℝ) * ℓ := by
        have : D * (ℓ - 1) ≤ D * ℓ := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        exact_mod_cast this
      linarith
    calc ∑ j ∈ S, ((dist bc i j : ℝ) ^ ((D : ℝ) - 2 * α))
        ≤ ∑ _j ∈ S, ((D : ℝ) * ℓ) ^ ((D : ℝ) - 2 * α) := Finset.sum_le_sum hterm
      _ = S.card * ((D : ℝ) * ℓ) ^ ((D : ℝ) - 2 * α) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ m0 * ((D : ℝ) * ℓ) ^ ((D : ℝ) - 2 * α) := by
          apply mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (by positivity)
      _ = ((D : ℝ) ^ ((D : ℝ) / 2 - α)) ^ 2 *
            ((nSites D ℓ : ℝ) ^ ((1 : ℝ) / 2 - α / D) * Real.sqrt m0) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hm0, rpow_sq' _ _ hDpos.le,
            rpow_sq' _ _ (Nat.cast_nonneg _), Real.mul_rpow hDpos.le hℓpos.le]
          unfold nSites
          rw [Nat.cast_pow, ← Real.rpow_natCast (ℓ : ℝ) D, ← Real.rpow_mul hℓpos.le]
          have e1 : 2 * ((D : ℝ) / 2 - α) = (D : ℝ) - 2 * α := by ring
          have e2 : (D : ℝ) * (2 * ((1 : ℝ) / 2 - α / D)) = (D : ℝ) - 2 * α := by
            field_simp
          rw [e1, e2]
          ring
  · rw [if_neg hα, if_neg hα]
    push Not at hα
    set γ := 2 * α - D with hγ
    have hγ0 : 0 ≤ γ := by rw [hγ]; linarith
    set p := γ / D with hp
    have hp0 : 0 ≤ p := div_nonneg hγ0 hDpos.le
    have hp1 : p < 1 := by rw [hp, div_lt_one hDpos, hγ]; linarith
    have hexp : (D : ℝ) - 2 * α = -γ := by rw [hγ]; ring
    rw [hexp]
    have h1 := sum_dist_rpow_le bc hD γ hγ0 i S hiS
    have h2 := sum_rpow_neg_le p hp0 hp1 S.card
    have h3 : (S.card : ℝ) ^ (1 - p) ≤ (m0 : ℝ) ^ (1 - p) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hS) (by linarith)
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ γ := Real.rpow_pos_of_pos (by norm_num) _
    have hq : 0 < 1 - p := by linarith
    have hfinal : ∑ j ∈ S, ((dist bc i j : ℝ) ^ (-γ)) ≤ (3 : ℝ) ^ γ * ((m0 : ℝ) ^ (1 - p) / (1 - p)) := by
      calc ∑ j ∈ S, ((dist bc i j : ℝ) ^ (-γ))
          ≤ (3 : ℝ) ^ γ * ∑ k ∈ Finset.range S.card, ((k : ℝ) + 1) ^ (-(γ / D)) := h1
        _ ≤ (3 : ℝ) ^ γ * ((S.card : ℝ) ^ (1 - p) / (1 - p)) :=
            mul_le_mul_of_nonneg_left h2 h3pos.le
        _ ≤ (3 : ℝ) ^ γ * ((m0 : ℝ) ^ (1 - p) / (1 - p)) := by
            apply mul_le_mul_of_nonneg_left _ h3pos.le
            exact div_le_div_of_nonneg_right h3 hq.le
    refine hfinal.trans (le_of_eq ?_)
    -- identify the constants
    have h2a : (2 : ℝ) - 2 * α / D = 1 - p := by
      rw [hp, hγ]; field_simp; ring
    have hpos2 : (0 : ℝ) < 2 - 2 * α / D := by rw [h2a]; exact hq
    rw [mul_pow, rpow_sq' _ _ (by unfold aD'; positivity), rpow_sq' _ _ hpos2.le,
      rpow_sq' _ _ hm0]
    unfold aD'
    rw [← Real.rpow_natCast (3 : ℝ) D, ← Real.rpow_mul (by norm_num)]
    have e1 : (D : ℝ) * (2 * ((2 * α - D) / (2 * D))) = γ := by rw [hγ]; field_simp
    have e2 : (2 : ℝ) * (1 - α / D) = 1 - p := by rw [hp, hγ]; field_simp; ring
    have e3 : (2 : ℝ) * (-(1 / 2 : ℝ)) = -1 := by norm_num
    rw [e1, e2, e3, h2a, Real.rpow_neg_one]
    field_simp

end CollectivityEntanglement


set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- the ℓ^∞ distance -/
def linf (bc : BC) {D ℓ : ℕ} (x y : Site D ℓ) : ℕ := Finset.univ.sup (fun k => coordDist bc ℓ (x k) (y k))

lemma linf_le_dist (bc : BC) {D ℓ : ℕ} (x y : Site D ℓ) : linf bc x y ≤ dist bc x y :=
  Finset.sup_le (fun k _ => coordDist_le_dist bc x y k)

lemma dist_le_linf (bc : BC) {D ℓ : ℕ} (x y : Site D ℓ) : dist bc x y ≤ D * linf bc x y := by
  unfold dist
  calc ∑ k, coordDist bc ℓ (x k) (y k) ≤ ∑ _k : Fin D, linf bc x y :=
        Finset.sum_le_sum (fun k _ => Finset.le_sup (f := fun k => coordDist bc ℓ (x k) (y k))
          (Finset.mem_univ k))
    _ = D * linf bc x y := by simp

lemma linf_lt (bc : BC) {D ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x y : Site D ℓ) : linf bc x y < ℓ := by
  have : linf bc x y ≤ ℓ - 1 := Finset.sup_le (fun k _ => coordDist_le bc ℓ (x k) (y k))
  omega

lemma linf_pos (bc : BC) {D ℓ : ℕ} (x y : Site D ℓ) (h : x ≠ y) : 1 ≤ linf bc x y := by
  have h1 := dist_pos bc x y h
  have h2 := dist_le_linf bc x y
  by_contra h3
  push Not at h3
  have : linf bc x y = 0 := by omega
  rw [this, mul_zero] at h2
  omega

/-- `#{j : ‖j − i‖_∞ = r} ≤ 2D(2r+1)^{D−1}` -/
lemma linf_sphere_card (bc : BC) {D ℓ : ℕ} (hD : 1 ≤ D) (i : Site D ℓ) (r : ℕ) :
    (Finset.univ.filter (fun j => linf bc i j = r)).card ≤ D * (2 * (2 * r + 1) ^ (D - 1)) := by
  have hne : (Finset.univ : Finset (Fin D)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set T : Fin D → Finset (Site D ℓ) := fun k => Fintype.piFinset (fun k' =>
    if k' = k then Finset.univ.filter (fun x => coordDist bc ℓ (i k') x = r)
    else Finset.univ.filter (fun x => coordDist bc ℓ (i k') x ≤ r)) with hT
  have hsub : Finset.univ.filter (fun j => linf bc i j = r) ⊆ Finset.univ.biUnion T := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup Finset.univ hne
      (fun k => coordDist bc ℓ (i k) (j k))
    rw [Finset.mem_biUnion]
    refine ⟨k, Finset.mem_univ _, ?_⟩
    rw [hT, Fintype.mem_piFinset]
    intro k'
    have hle : coordDist bc ℓ (i k') (j k') ≤ r := by
      rw [← hj]
      exact Finset.le_sup (f := fun k => coordDist bc ℓ (i k) (j k)) (Finset.mem_univ k')
    split_ifs with hkk
    · subst hkk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hj]
      exact hk.symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hle
  have hcardT : ∀ k, (T k).card ≤ 2 * (2 * r + 1) ^ (D - 1) := by
    intro k
    rw [hT, Fintype.card_piFinset]
    calc ∏ k', (if k' = k then Finset.univ.filter (fun x => coordDist bc ℓ (i k') x = r)
          else Finset.univ.filter (fun x => coordDist bc ℓ (i k') x ≤ r)).card
        ≤ ∏ k' : Fin D, (if k' = k then 2 else 2 * r + 1) := by
          apply Finset.prod_le_prod' (fun k' _ => ?_)
          split_ifs
          · exact coord_sphere_card bc ℓ (i k') r
          · exact coord_ball_card bc ℓ (i k') r
      _ = 2 * (2 * r + 1) ^ (D - 1) := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
          have h1 : (Finset.univ.filter (fun k' : Fin D => k' = k)).card = 1 := by
            rw [Finset.filter_eq' Finset.univ k]; simp
          have h2 : (Finset.univ.filter (fun k' : Fin D => ¬ k' = k)).card = D - 1 := by
            rw [Finset.filter_ne' Finset.univ k, Finset.card_erase_of_mem (Finset.mem_univ k),
              Finset.card_univ, Fintype.card_fin]
          rw [h1, h2, pow_one]
  calc (Finset.univ.filter (fun j => linf bc i j = r)).card
      ≤ (Finset.univ.biUnion T).card := Finset.card_le_card hsub
    _ ≤ ∑ k, (T k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k : Fin D, 2 * (2 * r + 1) ^ (D - 1) := Finset.sum_le_sum (fun k _ => hcardT k)
    _ = D * (2 * (2 * r + 1) ^ (D - 1)) := by simp

end CollectivityEntanglement


set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

lemma sum_inv_range_le (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∑ r ∈ Finset.range ℓ, (if r = 0 then (0 : ℝ) else 1 / (r : ℝ)) ≤ 1 + Real.log ℓ := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp only [Nat.add_one_ne_zero, if_false, if_true, add_zero]
  have h := harmonic_le_one_add_log m
  have e : ((harmonic m : ℚ) : ℝ) = ∑ i ∈ Finset.range m, 1 / ((i + 1 : ℕ) : ℝ) := by
    unfold harmonic
    push_cast
    simp [one_div]
  have hm : Real.log m ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp
    · apply Real.log_le_log (by exact_mod_cast h0); push_cast; linarith
  calc ∑ i ∈ Finset.range m, 1 / ((i + 1 : ℕ) : ℝ) = ((harmonic m : ℚ) : ℝ) := e.symm
    _ ≤ 1 + Real.log m := h
    _ ≤ 1 + Real.log ((m + 1 : ℕ) : ℝ) := by linarith

/-- the row sum `Σ_{j≠i} r_{ij}^{-D} ≤ 2D 3^{D−1}(1 + log ℓ)` -/
lemma row_sum_bound (bc : BC) {D ℓ : ℕ} (hD : 1 ≤ D) (hℓ : 2 ≤ ℓ) (i : Site D ℓ) :
    ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), ((dist bc i j : ℝ) ^ (-(D : ℝ))) ≤
      2 * D * (3 : ℝ) ^ (D - 1) * (1 + Real.log ℓ) := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  set g : ℕ → ℝ := fun r => ((r : ℝ)) ^ (-(D : ℝ)) with hg
  have step1 : ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), ((dist bc i j : ℝ) ^ (-(D : ℝ))) ≤
      ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), g (linf bc i j) := by
    apply Finset.sum_le_sum
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have h1 : (1 : ℝ) ≤ (linf bc i j : ℝ) := by exact_mod_cast linf_pos bc i j (Ne.symm hj)
    have h2 : (linf bc i j : ℝ) ≤ (dist bc i j : ℝ) := by exact_mod_cast linf_le_dist bc i j
    exact Real.rpow_le_rpow_of_nonpos (by linarith) h2 (by linarith)
  have step2 : ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), g (linf bc i j) =
      ∑ r ∈ Finset.range ℓ, ∑ j ∈ (Finset.univ.filter (fun j => j ≠ i)).filter
        (fun j => linf bc i j = r), g (linf bc i j) := by
    rw [Finset.sum_fiberwise_of_maps_to]
    intro j _
    exact Finset.mem_range.mpr (linf_lt bc (by omega) i j)
  have step3 : ∀ r ∈ Finset.range ℓ, ∑ j ∈ (Finset.univ.filter (fun j => j ≠ i)).filter
      (fun j => linf bc i j = r), g (linf bc i j) ≤
      2 * D * (3 : ℝ) ^ (D - 1) * (if r = 0 then (0 : ℝ) else 1 / (r : ℝ)) := by
    intro r _
    rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]), Finset.sum_const,
      nsmul_eq_mul]
    by_cases hr : r = 0
    · subst hr
      have : (Finset.univ.filter (fun j => j ≠ i)).filter (fun j => linf bc i j = 0) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have := linf_pos bc i j (Ne.symm hj.1)
        omega
      rw [this]; simp
    · rw [if_neg hr]
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
      have hcard : (((Finset.univ.filter (fun j => j ≠ i)).filter
          (fun j => linf bc i j = r)).card : ℝ) ≤ (D : ℝ) * (2 * (2 * (r : ℝ) + 1) ^ (D - 1)) := by
        have h1 : ((Finset.univ.filter (fun j => j ≠ i)).filter (fun j => linf bc i j = r)).card ≤
            (Finset.univ.filter (fun j => linf bc i j = r)).card := by
          apply Finset.card_le_card
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact hj.2
        have h2 := (h1.trans (linf_sphere_card bc hD i r))
        exact_mod_cast h2
      have hg_r : g r = ((r : ℝ) ^ D)⁻¹ := by
        rw [hg]; simp only; rw [Real.rpow_neg (by linarith), Real.rpow_natCast]
      rw [hg_r]
      have hrD : 0 < (r : ℝ) ^ D := by positivity
      have h3 : (2 * (r : ℝ) + 1) ^ (D - 1) ≤ (3 * (r : ℝ)) ^ (D - 1) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      have hrpow : (r : ℝ) ^ D = (r : ℝ) ^ (D - 1) * r := by
        rw [← pow_succ]; congr 1; omega
      calc (((Finset.univ.filter (fun j => j ≠ i)).filter (fun j => linf bc i j = r)).card : ℝ) *
            ((r : ℝ) ^ D)⁻¹
          ≤ ((D : ℝ) * (2 * (3 * (r : ℝ)) ^ (D - 1))) * ((r : ℝ) ^ D)⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            calc _ ≤ (D : ℝ) * (2 * (2 * (r : ℝ) + 1) ^ (D - 1)) := hcard
              _ ≤ _ := by gcongr
        _ = 2 * D * (3 : ℝ) ^ (D - 1) * (1 / (r : ℝ)) := by
            rw [mul_pow, hrpow]
            field_simp
  calc ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), ((dist bc i j : ℝ) ^ (-(D : ℝ)))
      ≤ ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), g (linf bc i j) := step1
    _ = _ := step2
    _ ≤ ∑ r ∈ Finset.range ℓ, 2 * D * (3 : ℝ) ^ (D - 1) *
          (if r = 0 then (0 : ℝ) else 1 / (r : ℝ)) := Finset.sum_le_sum step3
    _ = 2 * D * (3 : ℝ) ^ (D - 1) * ∑ r ∈ Finset.range ℓ, (if r = 0 then (0 : ℝ) else 1 / (r : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * D * (3 : ℝ) ^ (D - 1) * (1 + Real.log ℓ) := by
        apply mul_le_mul_of_nonneg_left (sum_inv_range_le ℓ (by omega)) (by positivity)

end CollectivityEntanglement


set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

lemma const_nat (D : ℕ) (hD : 3 ≤ D) : 2 * D * 3 ^ (D - 1) ≤ 2 ^ D * D ^ (D - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, D = k + 3 := ⟨D - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  rw [e1]
  have h1 : (k + 3) * 3 ^ (k + 1) ≤ (k + 3) ^ (k + 2) := by
    rw [pow_succ' (k + 3) (k + 1)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have h2 : 8 ≤ 2 ^ (k + 3) := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 2 * (k + 3) * 3 ^ (k + 2) = 6 * ((k + 3) * 3 ^ (k + 1)) := by ring
    _ ≤ 8 * ((k + 3) * 3 ^ (k + 1)) := Nat.mul_le_mul_right _ (by norm_num)
    _ ≤ 2 ^ (k + 3) * (k + 3) ^ (k + 2) := Nat.mul_le_mul h2 h1

lemma const_real (D : ℕ) (hD : 1 ≤ D) :
    2 * (D : ℝ) * (3 : ℝ) ^ (D - 1) ≤ aD D * (1 + Real.log D) := by
  unfold aD
  have hlog : 0 ≤ Real.log D := Real.log_nonneg (by exact_mod_cast hD)
  rcases (show D = 1 ∨ D = 2 ∨ 3 ≤ D by omega) with h | h | h
  · subst h; simp
  · subst h
    have := Real.log_two_gt_d9
    norm_num
    linarith
  · have h1 : ((2 * D * 3 ^ (D - 1) : ℕ) : ℝ) ≤ ((2 ^ D * D ^ (D - 1) : ℕ) : ℝ) := by
      exact_mod_cast const_nat D h
    push_cast at h1
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ D * (D : ℝ) ^ (D - 1) := by positivity
    nlinarith

end CollectivityEntanglement

/-- **Lemma 4** (weighted complement occupation and the `r^{-D}` pair sum). -/
theorem solution (D d : ℕ) (α : ℝ) (hD : 1 ≤ D) (hα0 : 0 ≤ α) (hαD : α < D) (hd : 2 ≤ d)
    (bc : CollectivityEntanglement.BC) (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (e : CollectivityEntanglement.RefVecs (CollectivityEntanglement.microDims D ℓ d))
    (he : e.IsUnit)
    (L : Finset (CollectivityEntanglement.Site D ℓ)) (hL : L.Nonempty) (hLc : Lᶜ.Nonempty) (m0 : ℕ)
    (hm0 : m0 ≤ Lᶜ.card) :
    (∀ i ∈ L, CollectivityEntanglement.opNorm (CollectivityEntanglement.piLe e Lᶜ m0 *
        (∑ j ∈ Lᶜ, (((CollectivityEntanglement.dist bc i j : ℝ) ^ ((D : ℝ) - 2 * α) : ℝ) : ℂ) •
          CollectivityEntanglement.Qproj e j) * CollectivityEntanglement.piLe e Lᶜ m0) ≤
      CollectivityEntanglement.Cocc1 D α ^ 2 *
        CollectivityEntanglement.Fnm D α (CollectivityEntanglement.nSites D ℓ) m0 ^ 2) ∧
    ∑ i ∈ L, ∑ j ∈ Lᶜ, (CollectivityEntanglement.dist bc i j : ℝ) ^ (-(D : ℝ)) ≤
      CollectivityEntanglement.Cocc2 D ^ 2 * L.card *
        Real.log (Real.exp 1 * CollectivityEntanglement.nSites D ℓ) := by
  open CollectivityEntanglement in
  constructor
  · intro i hi
    have hpl := piLe_M_piLe e he Lᶜ m0 (fun j => ((dist bc i j : ℝ) ^ ((D : ℝ) - 2 * α)))
    rw [hpl]
    apply opNorm_sector_sum_le e he Lᶜ m0 (fun S => ∑ j ∈ S, ((dist bc i j : ℝ) ^ ((D : ℝ) - 2 * α)))
    · intro S _
      exact Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      have hiS : i ∉ S := fun h => (Finset.mem_compl.mp (hS.1 h)) hi
      exact partI_bound bc α hD hα0 hαD hℓ i S hiS m0 hS.2
    · positivity
  · have hrow : ∀ i ∈ L, ∑ j ∈ Lᶜ, (dist bc i j : ℝ) ^ (-(D : ℝ)) ≤
        2 * D * (3 : ℝ) ^ (D - 1) * (1 + Real.log ℓ) := by
      intro i hi
      refine le_trans ?_ (row_sum_bound bc hD hℓ i)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro h
        rw [h] at hj
        exact (Finset.mem_compl.mp hj) hi
      · intro j _ _
        exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hlogℓ : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ℓ))
    have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
    have hc2 : Cocc2 D ^ 2 = aD D * (1 + Real.log D) := by
      unfold Cocc2
      rw [Real.sq_sqrt]
      have : 0 ≤ Real.log D := Real.log_nonneg hDr
      unfold aD
      positivity
    have hlog : Real.log (Real.exp 1 * nSites D ℓ) = 1 + D * Real.log ℓ := by
      unfold nSites
      have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
      rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp, Nat.cast_pow,
        Real.log_pow]
    rw [hc2, hlog]
    have hcon := const_real D hD
    have hpos : 0 ≤ 2 * (D : ℝ) * (3 : ℝ) ^ (D - 1) := by positivity
    calc ∑ i ∈ L, ∑ j ∈ Lᶜ, (dist bc i j : ℝ) ^ (-(D : ℝ))
        ≤ ∑ _i ∈ L, 2 * D * (3 : ℝ) ^ (D - 1) * (1 + Real.log ℓ) := Finset.sum_le_sum hrow
      _ = L.card * (2 * D * (3 : ℝ) ^ (D - 1) * (1 + Real.log ℓ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ L.card * (aD D * (1 + Real.log D) * (1 + D * Real.log ℓ)) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          have h1 : 1 + Real.log ℓ ≤ 1 + D * Real.log ℓ := by nlinarith
          calc 2 * D * (3 : ℝ) ^ (D - 1) * (1 + Real.log ℓ)
              ≤ aD D * (1 + Real.log D) * (1 + Real.log ℓ) :=
                mul_le_mul_of_nonneg_right hcon (by linarith)
            _ ≤ aD D * (1 + Real.log D) * (1 + D * Real.log ℓ) :=
                mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = aD D * (1 + Real.log D) * L.card * (1 + D * Real.log ℓ) := by ring
