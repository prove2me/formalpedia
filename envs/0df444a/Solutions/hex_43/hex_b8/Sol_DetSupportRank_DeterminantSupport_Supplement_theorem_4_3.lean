-- Prove2me | solution 1 for DetSupportRank.DeterminantSupport.Supplement.theorem_4_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:15:01.220304+00:00
-- url     : https://prove2.me/submissions/05b556cf-62de-4b20-9d0f-c430d1d42e57

import Definitions.hex_78.hex_b6.Def_DetSupportRank_DeterminantSupport_Supplement_PolynomialMatrices
import Definitions.hex_ff.hex_5b.Def_DetSupportRank_DeterminantSupport_Supplement_SpecialMatrices

noncomputable section
open scoped BigOperators

open DetSupportRank.DeterminantSupport.Supplement

namespace P2M_43b84564

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- the Clifford-type operator `v ↦ (ι v ∧ ·) + (ω v ⌋ ·)` -/
def cLin (ω : M →ₗ[R] Module.Dual R M) : M →ₗ[R] Module.End R (ExteriorAlgebra R M) :=
  (Algebra.lmul R (ExteriorAlgebra R M)).toLinearMap ∘ₗ ExteriorAlgebra.ι R +
    CliffordAlgebra.contractLeft ∘ₗ ω

lemma cLin_apply (ω : M →ₗ[R] Module.Dual R M) (v : M) (x : ExteriorAlgebra R M) :
    cLin ω v x = ExteriorAlgebra.ι R v * x + CliffordAlgebra.contractLeft (ω v) x := rfl

lemma cLin_sq (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) (v : M) :
    cLin ω v * cLin ω v = 0 := by
  refine LinearMap.ext fun x => ?_
  rw [Module.End.mul_apply, cLin_apply, cLin_apply, LinearMap.zero_apply, map_add,
    CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_contractLeft, hω, zero_smul,
    mul_add, ← mul_assoc, ExteriorAlgebra.ι_sq_zero]
  simp

def bigC (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) :
    ExteriorAlgebra R M →ₐ[R] Module.End R (ExteriorAlgebra R M) :=
  ExteriorAlgebra.lift R ⟨cLin ω, cLin_sq ω hω⟩

def T (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) {m : ℕ} (v : Fin m → M) :
    ExteriorAlgebra R M :=
  bigC ω hω (ExteriorAlgebra.ιMulti R m v) 1

lemma T_zero (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) (v : Fin 0 → M) :
    T ω hω v = 1 := by
  simp [T]

lemma T_succ (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) {m : ℕ} (v : Fin (m+1) → M) :
    T ω hω v = cLin ω (v 0) (T ω hω (Matrix.vecTail v)) := by
  rw [T, ExteriorAlgebra.ιMulti_succ_apply, map_mul, Module.End.mul_apply]
  rw [bigC, ExteriorAlgebra.lift_ι_apply]
  rfl

lemma T_cons (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) {m : ℕ} (a : M) (v : Fin m → M) :
    T ω hω (Fin.cons a v : Fin (m+1) → M) = cLin ω a (T ω hω v) := by
  rw [T_succ]
  rfl

lemma contract_T (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) (d : Module.Dual R M) :
    ∀ {m : ℕ} (v : Fin (m+1) → M), CliffordAlgebra.contractLeft d (T ω hω v) =
      ∑ r : Fin (m+1), ((-1 : R) ^ (r : ℕ) * d (v r)) • T ω hω (v ∘ r.succAbove) := by
  intro m
  induction m with
  | zero =>
    intro v
    rw [T_succ, T_zero, cLin_apply, CliffordAlgebra.contractLeft_one, add_zero, mul_one,
      CliffordAlgebra.contractLeft_ι]
    simp [T_zero, Algebra.algebraMap_eq_smul_one]
  | succ m ih =>
    intro v
    rw [T_succ, cLin_apply, map_add, CliffordAlgebra.contractLeft_ι_mul,
      CliffordAlgebra.contractLeft_comm, ih, Fin.sum_univ_succ (n := m + 1)]
    have h1 : ∀ r : Fin (m+1), v ∘ (r.succ).succAbove =
        Fin.cons (v 0) (Matrix.vecTail v ∘ r.succAbove) := by
      intro r
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp [Fin.succ_succAbove_succ, Matrix.vecTail]
    simp only [h1, T_cons, cLin_apply, Finset.mul_sum, map_sum, map_smul, mul_smul_comm,
      Fin.succAbove_zero]
    have h2 : v ∘ Fin.succ = Matrix.vecTail v := rfl
    rw [h2]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ]
    rw [sub_eq_add_neg, add_assoc, ← neg_add, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Matrix.vecTail, Function.comp_apply, smul_add, mul_neg_one, neg_mul, neg_smul]
    rw [neg_add]

def pfAlt (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) (m : ℕ) :
    M [⋀^Fin m]→ₗ[R] R :=
  (ExteriorAlgebra.algebraMapInv.toLinearMap ∘ₗ
    LinearMap.applyₗ (1 : ExteriorAlgebra R M) ∘ₗ (bigC ω hω).toLinearMap).compAlternatingMap
    (ExteriorAlgebra.ιMulti R m)

lemma pfAlt_apply (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) {m : ℕ} (v : Fin m → M) :
    pfAlt ω hω m v = ExteriorAlgebra.algebraMapInv (T ω hω v) := rfl


lemma pfAlt_zero (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) (v : Fin 0 → M) :
    pfAlt ω hω 0 v = 1 := by
  rw [pfAlt_apply, T_zero, map_one]

lemma algebraMapInv_ι_mul (a : M) (x : ExteriorAlgebra R M) :
    ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι R a * x) = 0 := by
  rw [map_mul]
  simp [ExteriorAlgebra.algebraMapInv]

lemma pfAlt_one (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) (v : Fin 1 → M) :
    pfAlt ω hω 1 v = 0 := by
  rw [pfAlt_apply, T_succ, cLin_apply, map_add, algebraMapInv_ι_mul, T_zero,
    CliffordAlgebra.contractLeft_one, map_zero, add_zero]

lemma pfAlt_succ_succ (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) {m : ℕ}
    (v : Fin (m+2) → M) :
    pfAlt ω hω (m+2) v = ∑ r : Fin (m+1),
      ((-1 : R) ^ (r : ℕ) * ω (v 0) (v r.succ)) * pfAlt ω hω m (fun i => v (r.succAbove i).succ) := by
  rw [pfAlt_apply, T_succ, cLin_apply, map_add, algebraMapInv_ι_mul, zero_add, contract_T,
    map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, smul_eq_mul, pfAlt_apply]
  rfl

/-! ### The dense alternating form on `Fin n → R` -/

def denseFun {n : ℕ} (v w : Fin n → R) : R :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then v i * w j - v j * w i else 0

def omegaD (n : ℕ) : (Fin n → R) →ₗ[R] Module.Dual R (Fin n → R) :=
  LinearMap.mk₂ R denseFun
    (fun v v' w => by
      simp only [denseFun, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> (try simp only [Pi.add_apply]) <;> ring)
    (fun c v w => by
      simp only [denseFun, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul]) <;> ring)
    (fun v w w' => by
      simp only [denseFun, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> (try simp only [Pi.add_apply]) <;> ring)
    (fun c v w => by
      simp only [denseFun, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul]) <;> ring)

lemma omegaD_apply {n : ℕ} (v w : Fin n → R) : omegaD n v w = denseFun v w := by
  simp [omegaD]

lemma omegaD_self {n : ℕ} (v : Fin n → R) : omegaD n v v = 0 := by
  rw [omegaD_apply, denseFun]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs <;> ring

lemma omegaD_single {n : ℕ} (a b : Fin n) (hab : a < b) :
    omegaD n (Pi.single a (1 : R)) (Pi.single b 1) = 1 := by
  rw [omegaD_apply, denseFun]
  have key : ∀ i j : Fin n, (if i < j then (Pi.single a (1:R) : Fin n → R) i *
      (Pi.single b (1:R) : Fin n → R) j -
      (Pi.single a (1:R) : Fin n → R) j * (Pi.single b (1:R) : Fin n → R) i else 0) =
      if i = a then (if j = b then (1:R) else 0) else 0 := by
    intro i j
    by_cases hi : i = a
    · subst hi
      by_cases hj : j = b
      · subst hj; simp [hab, hab.ne']
      · simp [hj, hab.ne']
    · by_cases hj : j = a
      · subst hj
        by_cases hib : i = b
        · subst hib; simp [hi, not_lt.mpr hab.le]
        · simp [hi, hib]
      · simp [hi, hj]
  simp only [key]
  simp

lemma sum_neg_one_pow_odd (k : ℕ) : ∑ r ∈ Finset.range (2 * k + 1), (-1 : R) ^ r = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have h1 : (-1:R)^(2*k+1) = -1 := by rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    have h2 : (-1:R)^(2*k+1+1) = 1 := by rw [pow_succ, h1, neg_one_mul, neg_neg]
    rw [h1, h2]; ring

lemma sum_fin_neg_one_pow (m : ℕ) (hm : Even m) : ∑ r : Fin (m + 1), (-1 : R) ^ (r : ℕ) = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun r => (-1 : R) ^ r)]
  obtain ⟨k, rfl⟩ := hm
  rw [← two_mul]
  exact sum_neg_one_pow_odd k

lemma pfAlt_dense_basis (n : ℕ) :
    ∀ (m : ℕ), Even m → ∀ (j : Fin m → Fin n), StrictMono j →
      pfAlt (omegaD (R := R) n) omegaD_self m
        (fun i => (Pi.single (j i) (1 : R) : Fin n → R)) = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm j hj
    match m, ih, hm, j, hj with
    | 0, _, _, j, _ => exact pfAlt_zero _ _ _
    | 1, _, hm, _, _ => exact absurd hm (by decide)
    | m + 2, ih, hm, j, hj =>
      have hm' : Even m := by
        rcases hm with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      refine (pfAlt_succ_succ (omegaD (R := R) n) omegaD_self (m := m)
        (fun i => (Pi.single (j i) (1 : R) : Fin n → R))).trans ?_
      have h1 : ∀ r : Fin (m + 1), pfAlt (omegaD (R := R) n) omegaD_self m
          (fun i => (Pi.single (j (r.succAbove i).succ) (1 : R) : Fin n → R)) = 1 := by
        intro r
        exact ih m (by omega) hm' (fun i => j (r.succAbove i).succ)
          (hj.comp (Fin.strictMono_succ.comp (Fin.strictMono_succAbove r)))
      have h2 : ∀ r : Fin (m + 1),
          omegaD n (Pi.single (j 0) (1 : R)) (Pi.single (j r.succ) (1 : R)) = 1 := by
        intro r
        exact omegaD_single _ _ (hj (Fin.succ_pos r))
      simp only [h1, h2, mul_one]
      exact sum_fin_neg_one_pow m hm'

lemma pfAlt_eq_det {n : ℕ} (ω : (Fin n → R) →ₗ[R] Module.Dual R (Fin n → R)) (hω : ∀ v, ω v v = 0)
    (X : Matrix (Fin n) (Fin n) R) :
    pfAlt ω hω n (fun i => X i) =
      pfAlt ω hω n (fun i => Pi.single i (1 : R)) * X.det := by
  have h := (pfAlt ω hω n).eq_smul_basis_det (Pi.basisFun R (Fin n))
  have h2 := congrArg (fun f => f (fun i => X i)) h
  simp only [AlternatingMap.smul_apply, Pi.basisFun_det_apply, smul_eq_mul] at h2
  rw [h2]
  congr 1
  · congr 1
    funext i
    simp [Pi.basisFun_apply]




/-! ### The sparse (block diagonal) alternating form -/

def sparseFun {n : ℕ} (v w : Fin n → R) : R :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ i.val / 2 = j.val / 2 then v i * w j - v j * w i else 0

def omegaS (n : ℕ) : (Fin n → R) →ₗ[R] Module.Dual R (Fin n → R) :=
  LinearMap.mk₂ R sparseFun
    (fun v v' w => by
      simp only [sparseFun, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> (try simp only [Pi.add_apply]) <;> ring)
    (fun c v w => by
      simp only [sparseFun, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul]) <;> ring)
    (fun v w w' => by
      simp only [sparseFun, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> (try simp only [Pi.add_apply]) <;> ring)
    (fun c v w => by
      simp only [sparseFun, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul]) <;> ring)

lemma omegaS_apply {n : ℕ} (v w : Fin n → R) : omegaS n v w = sparseFun v w := by
  simp [omegaS]

lemma omegaS_self {n : ℕ} (v : Fin n → R) : omegaS n v v = 0 := by
  rw [omegaS_apply, sparseFun]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs <;> ring

lemma omegaS_single {n : ℕ} (a b : Fin n) (hab : a < b) :
    omegaS n (Pi.single a (1 : R)) (Pi.single b 1) = if a.val / 2 = b.val / 2 then 1 else 0 := by
  rw [omegaS_apply, sparseFun]
  have key : ∀ i j : Fin n, (if i < j ∧ i.val / 2 = j.val / 2 then
      (Pi.single a (1:R) : Fin n → R) i * (Pi.single b (1:R) : Fin n → R) j -
      (Pi.single a (1:R) : Fin n → R) j * (Pi.single b (1:R) : Fin n → R) i else 0) =
      if i = a then (if j = b then (if a.val / 2 = b.val / 2 then (1:R) else 0) else 0) else 0 := by
    intro i j
    by_cases hi : i = a
    · subst hi
      by_cases hj : j = b
      · subst hj; simp [hab, hab.ne']
      · simp [hj, hab.ne']
    · by_cases hj : j = a
      · subst hj
        by_cases hib : i = b
        · subst hib; simp [hi, not_lt.mpr hab.le]
        · simp [hi, hib]
      · simp [hi, hj]
  simp only [key]
  simp

def BlockClosed {n : ℕ} (S : Set (Fin n)) : Prop :=
  ∀ x y : Fin n, x.val / 2 = y.val / 2 → x ∈ S → y ∈ S

lemma blockClosed_iff {n m : ℕ} (hn : Even n) (j : Fin (m+2) → Fin n) (hj : StrictMono j) :
    BlockClosed (Set.range j) ↔
      ((j 0).val / 2 = (j (0 : Fin (m+1)).succ).val / 2 ∧
        BlockClosed (Set.range (fun i : Fin m => j i.succ.succ))) := by
  have h01 : j 0 < j (0 : Fin (m+1)).succ := hj (Fin.succ_pos 0)
  have h01' : (j 0).val < (j (0 : Fin (m+1)).succ).val := h01
  have hge : ∀ k : Fin m, (j (0 : Fin (m+1)).succ).val < (j k.succ.succ).val := fun k =>
    hj (Fin.succ_lt_succ_iff.mpr (Fin.succ_pos k))
  constructor
  · intro hc
    have heven : (j 0).val % 2 = 0 := by
      by_contra hodd
      have hy : (⟨(j 0).val - 1, by omega⟩ : Fin n) ∈ Set.range j :=
        hc (j 0) _ (by show (j 0).val / 2 = ((j 0).val - 1) / 2; omega) ⟨0, rfl⟩
      obtain ⟨k, hk⟩ := hy
      have hk' : (j k).val = (j 0).val - 1 := congrArg Fin.val hk
      have h' : (j 0).val ≤ (j k).val := hj.monotone (Fin.zero_le k)
      omega
    have hlt : (j 0).val + 1 < n := by
      obtain ⟨t, ht⟩ := hn
      have := (j 0).isLt
      omega
    have hy : (⟨(j 0).val + 1, hlt⟩ : Fin n) ∈ Set.range j :=
      hc (j 0) _ (by show (j 0).val / 2 = ((j 0).val + 1) / 2; omega) ⟨0, rfl⟩
    obtain ⟨k, hk⟩ := hy
    have hk' : (j k).val = (j 0).val + 1 := congrArg Fin.val hk
    have hj1 : (j (0 : Fin (m+1)).succ).val = (j 0).val + 1 := by
      rcases Fin.eq_zero_or_eq_succ k with h0 | ⟨k', rfl⟩
      · subst h0; omega
      · have h1 : (j (0 : Fin (m+1)).succ).val ≤ (j k'.succ).val :=
          hj.monotone (Fin.succ_le_succ_iff.mpr (Fin.zero_le k'))
        omega
    refine ⟨by omega, ?_⟩
    rintro x y hxy ⟨k, rfl⟩
    have hxy' : (j k.succ.succ).val / 2 = y.val / 2 := hxy
    obtain ⟨l, hl⟩ := hc _ y hxy' ⟨k.succ.succ, rfl⟩
    have hk2 := hge k
    rcases Fin.eq_zero_or_eq_succ l with h0 | ⟨l1, rfl⟩
    · subst h0
      rw [← hl] at hxy'
      omega
    · rcases Fin.eq_zero_or_eq_succ l1 with h0 | ⟨l2, rfl⟩
      · subst h0
        rw [← hl] at hxy'
        omega
      · exact ⟨l2, hl⟩
  · rintro ⟨h01d, hc'⟩ x y hxy ⟨k, rfl⟩
    rcases Fin.eq_zero_or_eq_succ k with h0 | ⟨k1, rfl⟩
    · subst h0
      by_cases hy : y.val = (j 0).val
      · exact ⟨0, Fin.ext hy.symm⟩
      · exact ⟨(0 : Fin (m+1)).succ, Fin.ext (by omega)⟩
    · rcases Fin.eq_zero_or_eq_succ k1 with h0 | ⟨k2, rfl⟩
      · subst h0
        by_cases hy : y.val = (j 0).val
        · exact ⟨0, Fin.ext hy.symm⟩
        · exact ⟨(0 : Fin (m+1)).succ, Fin.ext (by omega)⟩
      · obtain ⟨l, hl⟩ := hc' _ y hxy ⟨k2, rfl⟩
        exact ⟨l.succ.succ, hl⟩

lemma pfAlt_sparse_basis (n : ℕ) (hn : Even n) :
    ∀ (m : ℕ), Even m → ∀ (j : Fin m → Fin n), StrictMono j →
      (BlockClosed (Set.range j) → pfAlt (omegaS (R := R) n) omegaS_self m
        (fun i => (Pi.single (j i) (1 : R) : Fin n → R)) = 1) ∧
      (¬ BlockClosed (Set.range j) → pfAlt (omegaS (R := R) n) omegaS_self m
        (fun i => (Pi.single (j i) (1 : R) : Fin n → R)) = 0) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm j hj
    match m, ih, hm, j, hj with
    | 0, _, _, j, _ =>
      refine ⟨fun _ => pfAlt_zero _ _ _, fun h => absurd ?_ h⟩
      intro x y _ hx
      obtain ⟨k, _⟩ := hx
      exact k.elim0
    | 1, _, hm, _, _ => exact absurd hm (by decide)
    | m + 2, ih, hm, j, hj =>
      have hm' : Even m := by
        rcases hm with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      have h01 : j 0 < j (0 : Fin (m+1)).succ := hj (Fin.succ_pos 0)
      have hred : pfAlt (omegaS (R := R) n) omegaS_self (m+2)
          (fun i => (Pi.single (j i) (1 : R) : Fin n → R)) =
          (if (j 0).val / 2 = (j (0 : Fin (m+1)).succ).val / 2 then 1 else 0) *
            pfAlt (omegaS (R := R) n) omegaS_self m
              (fun i => (Pi.single (j i.succ.succ) (1 : R) : Fin n → R)) := by
        rw [pfAlt_succ_succ, Fin.sum_univ_succ]
        have hrest : ∀ r : Fin m, omegaS n (Pi.single (j 0) (1 : R))
            (Pi.single (j r.succ.succ) (1 : R)) = 0 := by
          intro r
          have h2 : j (0 : Fin (m+1)).succ < j r.succ.succ :=
            hj (Fin.succ_lt_succ_iff.mpr (Fin.succ_pos r))
          have h1' : (j 0).val < (j (0 : Fin (m+1)).succ).val := h01
          have h2' : (j (0 : Fin (m+1)).succ).val < (j r.succ.succ).val := h2
          rw [omegaS_single _ _ (h01.trans h2), if_neg (by omega)]
        simp only [hrest, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
        rw [omegaS_single _ _ h01]
        simp only [Fin.val_zero, pow_zero, one_mul, Fin.zero_succAbove]
      have hj' : StrictMono (fun i : Fin m => j i.succ.succ) :=
        hj.comp (Fin.strictMono_succ.comp Fin.strictMono_succ)
      obtain ⟨ih1, ih2⟩ := ih m (by omega) hm' (fun i => j i.succ.succ) hj'
      rw [hred, blockClosed_iff hn j hj]
      constructor
      · rintro ⟨h1, h2⟩
        rw [if_pos h1, ih1 h2, one_mul]
      · intro h
        by_cases h1 : (j 0).val / 2 = (j (0 : Fin (m+1)).succ).val / 2
        · have h2 : ¬ BlockClosed (Set.range (fun i : Fin m => j i.succ.succ)) :=
            fun h2 => h ⟨h1, h2⟩
          rw [ih2 h2, mul_zero]
        · rw [if_neg h1, zero_mul]

lemma pfS_id {n : ℕ} (hn : Even n) :
    pfAlt (omegaS (R := R) n) omegaS_self n (fun i => (Pi.single i (1 : R) : Fin n → R)) = 1 :=
  (pfAlt_sparse_basis n hn n hn id strictMono_id).1 (fun _ y _ _ => ⟨y, rfl⟩)

/-! ### Cauchy–Binet type expansion of alternating maps -/

theorem alt_expand {N k : ℕ} (f : (Fin N → R) [⋀^Fin k]→ₗ[R] R) (Y : Matrix (Fin k) (Fin N) R) :
    f (fun i => Y i) = ∑ J ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N)),
      if h : J.card = k then
        (Y.submatrix id (J.orderEmbOfFin h)).det *
          f (fun l => (Pi.single (J.orderEmbOfFin h l) (1 : R) : Fin N → R))
      else 0 := by
  set b := Pi.basisFun R (Fin N) with hb
  set B := b.exteriorPower k with hB
  set φ := exteriorPower.alternatingMapLinearEquiv f with hφ
  have h1 : f (fun i => Y i) = φ (exteriorPower.ιMulti R k (fun i => Y i)) := by
    rw [hφ, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rw [h1, ← B.sum_repr (exteriorPower.ιMulti R k (fun i => Y i)), map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [Finset.sum_subtype (p := fun J => J ∈ Set.powersetCard (Fin N) k)
    (Finset.powersetCard k Finset.univ) (fun J => by simp [Set.powersetCard.mem_iff])]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs : (s : Finset (Fin N)).card = k := s.prop
  rw [dif_pos hs, hB, exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
    exteriorPower.basis_apply, exteriorPower.ιMulti_family, hφ,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  congr 1
  congr 1
  funext l
  simp [hb, Set.powersetCard.ofFinEmbEquiv_symm_apply]


/-! ### Formula (4) -/

section F4
open DetSupportRank.DeterminantSupport.Supplement

variable {F : Type*} [Field F]

lemma pf_orderEmb {n : ℕ} (ω : (Fin n → MvPolynomial (Fin n × Fin n) F) →ₗ[MvPolynomial (Fin n × Fin n) F]
      Module.Dual (MvPolynomial (Fin n × Fin n) F) (Fin n → MvPolynomial (Fin n × Fin n) F))
    (hω : ∀ v, ω v v = 0) (I : Finset (Fin n)) (k : ℕ) (h : I.card = k) :
    pfAlt ω hω I.card (fun i => variableMatrix F n n (I.orderEmbOfFin rfl i)) =
      pfAlt ω hω k (fun i => variableMatrix F n n (I.orderEmbOfFin h i)) := by
  subst h; rfl

/-- sums of maximal minors of a row selection are dense Pfaffians -/
lemma sumMinors_eq_pf {n : ℕ} (I : Finset (Fin n)) (hI : Even I.card) :
    sumColumnMinors (F := F) I I.card =
      pfAlt (omegaD n) omegaD_self I.card (fun i => variableMatrix F n n (I.orderEmbOfFin rfl i)) := by
  have := alt_expand (pfAlt (omegaD (R := MvPolynomial (Fin n × Fin n) F) n) omegaD_self I.card)
    ((variableMatrix F n n).submatrix (I.orderEmbOfFin rfl) id)
  refine Eq.trans ?_ this.symm
  unfold sumColumnMinors variableMinor determinantMinor
  refine Finset.sum_congr rfl fun J _ => ?_
  by_cases hJ : J.card = I.card
  · rw [dif_pos hJ, dif_pos hJ, pfAlt_dense_basis n I.card hI _ (J.orderEmbOfFin hJ).strictMono,
      mul_one]
    rfl
  · rw [dif_neg hJ, dif_neg hJ]

lemma mem_firstRowPair {n : ℕ} (r x : Fin n) : x ∈ firstRowPair r ↔ x.val = 0 ∨ x = r := by
  simp [firstRowPair]

lemma firstRowPair_succ_eq {m : ℕ} (r : Fin (m+1)) :
    firstRowPair (r.succ : Fin (m+2)) = {0, r.succ} := by
  ext x
  rw [mem_firstRowPair, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · exact Or.inl (Fin.ext h)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (by rw [h]; rfl)
    · exact Or.inr h

lemma card_firstRowPair_succ {m : ℕ} (r : Fin (m+1)) : (firstRowPair (r.succ : Fin (m+2))).card = 2 := by
  rw [firstRowPair_succ_eq, Finset.card_pair (Fin.succ_ne_zero r).symm]

lemma card_compl_firstRowPair_succ {m : ℕ} (r : Fin (m+1)) :
    (Finset.univ \ firstRowPair (r.succ : Fin (m+2))).card = m := by
  rw [Finset.card_univ_sdiff, card_firstRowPair_succ, Fintype.card_fin]; omega

lemma orderEmb_compl_firstRowPair {m : ℕ} (r : Fin (m+1)) :
    (Finset.univ \ firstRowPair (r.succ : Fin (m+2))).orderEmbOfFin
      (card_compl_firstRowPair_succ r) = fun i => (r.succAbove i).succ := by
  symm
  refine Finset.orderEmbOfFin_unique _ (fun i => ?_) (Fin.strictMono_succ.comp (Fin.strictMono_succAbove r))
  rw [Finset.mem_sdiff, mem_firstRowPair]
  refine ⟨Finset.mem_univ _, ?_⟩
  rintro (h | h)
  · exact Fin.succ_ne_zero _ (Fin.ext h)
  · exact Fin.succAbove_ne r i (Fin.succ_injective _ h)

lemma orderEmb_firstRowPair {m : ℕ} (r : Fin (m+1)) :
    (firstRowPair (r.succ : Fin (m+2))).orderEmbOfFin (card_firstRowPair_succ r) = ![0, r.succ] := by
  symm
  refine Finset.orderEmbOfFin_unique _ (fun i => ?_) ?_
  · rw [mem_firstRowPair]
    fin_cases i
    · left; rfl
    · right; rfl
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [Fin.lt_def]

lemma pf_two {n : ℕ} (ω : (Fin n → MvPolynomial (Fin n × Fin n) F) →ₗ[MvPolynomial (Fin n × Fin n) F]
      Module.Dual (MvPolynomial (Fin n × Fin n) F) (Fin n → MvPolynomial (Fin n × Fin n) F))
    (hω : ∀ v, ω v v = 0) (u w : Fin n → MvPolynomial (Fin n × Fin n) F) :
    pfAlt ω hω 2 ![u, w] = ω u w := by
  rw [pfAlt_succ_succ, Fin.sum_univ_one, pfAlt_zero]
  simp

lemma det_decomp (j : ℕ)
    (ω : (Fin (2*j+2) → MvPolynomial (Fin (2*j+2) × Fin (2*j+2)) F) →ₗ[MvPolynomial (Fin (2*j+2) × Fin (2*j+2)) F]
      Module.Dual (MvPolynomial (Fin (2*j+2) × Fin (2*j+2)) F)
        (Fin (2*j+2) → MvPolynomial (Fin (2*j+2) × Fin (2*j+2)) F))
    (hω : ∀ v, ω v v = 0)
    (hbasis : pfAlt ω hω (2*j+2)
      (fun i => (Pi.single i (1 : MvPolynomial (Fin (2*j+2) × Fin (2*j+2)) F) : Fin (2*j+2) → _)) = 1) :
    determinantPolynomial F (2*j+2) = ∑ r : Fin (2*j+1),
      ((-1 : MvPolynomial (Fin (2*j+2) × Fin (2*j+2)) F) ^ (r : ℕ) *
        ω (variableMatrix F (2*j+2) (2*j+2) 0) (variableMatrix F (2*j+2) (2*j+2) r.succ)) *
      pfAlt ω hω (2*j) (fun i => variableMatrix F (2*j+2) (2*j+2) (r.succAbove i).succ) := by
  have hdet := pfAlt_eq_det ω hω (variableMatrix F (2*j+2) (2*j+2))
  rw [hbasis, one_mul] at hdet
  rw [determinantPolynomial, ← hdet, pfAlt_succ_succ]

lemma sum_filter_succ {m : ℕ} {β : Type*} [AddCommMonoid β] (G : Fin (m+2) → β) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin (m+2) => r.val ≠ 0), G r = ∑ r : Fin (m+1), G r.succ := by
  rw [Finset.sum_filter, Fin.sum_univ_succ]
  simp

lemma C_sign {σ' : Type*} (k : ℕ) :
    (MvPolynomial.C ((-1 : F) ^ (k + 1 + 1)) : MvPolynomial σ' F) = (-1) ^ k := by
  rw [map_pow, map_neg, map_one, pow_add, pow_add]; simp

theorem formula4 (j : ℕ) (hj : 1 ≤ j) :
    determinantPolynomial F (2*j+2) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin (2*j+2) => r.val ≠ 0),
        MvPolynomial.C ((-1 : F) ^ (r.val + 1)) *
          sumColumnMinors (firstRowPair r) 2 *
          sumColumnMinors (Finset.univ \ firstRowPair r) (2*j+2 - 2) := by
  rw [det_decomp j (omegaD (2*j+2)) omegaD_self
    (pfAlt_dense_basis (2*j+2) (2*j+2) ⟨j + 1, by omega⟩ id strictMono_id), sum_filter_succ]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fin.val_succ, C_sign]
  congr 2
  · have h2 : sumColumnMinors (F := F) (firstRowPair (r.succ : Fin (2*j+2))) 2 =
        sumColumnMinors (F := F) (firstRowPair (r.succ : Fin (2*j+2)))
          (firstRowPair (r.succ : Fin (2*j+2))).card := by
      rw [card_firstRowPair_succ r]
    rw [h2, sumMinors_eq_pf _ (by rw [card_firstRowPair_succ]; decide),
      pf_orderEmb _ _ _ 2 (card_firstRowPair_succ r), orderEmb_firstRowPair]
    refine (pf_two (omegaD (2*j+2)) omegaD_self _ _).symm.trans ?_
    congr 1
    funext i
    fin_cases i <;> rfl
  · rw [show 2 * j + 2 - 2 = (Finset.univ \ firstRowPair (r.succ : Fin (2*j+2))).card by
        rw [card_compl_firstRowPair_succ]; omega,
      sumMinors_eq_pf _ (by rw [card_compl_firstRowPair_succ]; exact ⟨j, by ring⟩),
      pf_orderEmb _ _ _ (2*j) (card_compl_firstRowPair_succ r), orderEmb_compl_firstRowPair]

/-! ### Formula (5): the sparse form -/

lemma mem_adjacentBlock {n : ℕ} (b : Fin (n / 2)) (x : Fin n) :
    x ∈ adjacentBlock b ↔ x.val / 2 = b.val := by
  simp only [adjacentBlock, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

lemma card_adjacentBlock {n : ℕ} (hn : Even n) (b : Fin (n / 2)) : (adjacentBlock b).card = 2 := by
  have hb := b.isLt
  obtain ⟨t, ht⟩ := hn
  have h1 : 2 * b.val < n := by omega
  have h2 : 2 * b.val + 1 < n := by omega
  have : adjacentBlock b = {⟨2 * b.val, h1⟩, ⟨2 * b.val + 1, h2⟩} := by
    ext x
    simp only [adjacentBlock, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
  rw [this, Finset.card_pair]
  intro h
  have := congrArg Fin.val h
  simp at this

lemma blockClosed_adjacentBlock {n : ℕ} (b : Fin (n / 2)) :
    BlockClosed ((adjacentBlock b : Finset (Fin n)) : Set (Fin n)) := by
  intro x y hxy hx
  rw [Finset.mem_coe, mem_adjacentBlock] at hx ⊢
  omega

lemma blockClosed_card_two {n : ℕ} (hn : Even n) (J : Finset (Fin n)) (hJ : J.card = 2)
    (hc : BlockClosed (J : Set (Fin n))) : ∃ b : Fin (n / 2), J = adjacentBlock b := by
  obtain ⟨x, hx⟩ : J.Nonempty := by rw [← Finset.card_pos, hJ]; norm_num
  have hb : x.val / 2 < n / 2 := by
    have := x.isLt
    obtain ⟨t, ht⟩ := hn
    omega
  refine ⟨⟨x.val / 2, hb⟩, ?_⟩
  symm
  refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by rw [hJ, card_adjacentBlock hn])
  rw [mem_adjacentBlock] at hy
  exact hc x y hy.symm hx

lemma blockClosed_compl {n : ℕ} (J : Finset (Fin n)) :
    BlockClosed ((Finset.univ \ J : Finset (Fin n)) : Set (Fin n)) ↔
      BlockClosed (J : Set (Fin n)) := by
  constructor
  · intro h x y hxy hx
    by_contra hy
    have hy' : y ∈ ((Finset.univ \ J : Finset (Fin n)) : Set (Fin n)) := by
      rw [Finset.mem_coe, Finset.mem_sdiff]
      exact ⟨Finset.mem_univ _, hy⟩
    have := h y x hxy.symm hy'
    rw [Finset.mem_coe, Finset.mem_sdiff] at this
    exact this.2 hx
  · intro h x y hxy hx
    rw [Finset.mem_coe, Finset.mem_sdiff] at hx ⊢
    exact ⟨Finset.mem_univ _, fun hy => hx.2 (h y x hxy.symm hy)⟩

lemma closed_iff_two {n : ℕ} (hn : Even n) (J : Finset (Fin n)) (hJ : J.card = 2) :
    BlockClosed (J : Set (Fin n)) ↔ ∃ b : Fin (n / 2), J = adjacentBlock b := by
  refine ⟨blockClosed_card_two hn J hJ, ?_⟩
  rintro ⟨b, rfl⟩
  exact blockClosed_adjacentBlock b

lemma closed_iff_compl_two {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) (J : Finset (Fin n))
    (hJ : J.card = n - 2) :
    BlockClosed (J : Set (Fin n)) ↔ ∃ b : Fin (n / 2), J = Finset.univ \ adjacentBlock b := by
  have hc : (Finset.univ \ J).card = 2 := by
    rw [Finset.card_univ_sdiff, Fintype.card_fin, hJ]
    omega
  rw [← blockClosed_compl, closed_iff_two hn _ hc]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    rw [← hb, Finset.sdiff_sdiff_eq_self (Finset.subset_univ J)]
  · rintro ⟨b, rfl⟩
    exact ⟨b, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)⟩

lemma adjacentBlock_injective {n : ℕ} (hn : Even n) :
    Function.Injective (adjacentBlock (n := n)) := by
  intro b b' h
  have hlt : 2 * b.val < n := by
    have := b.isLt
    obtain ⟨t, ht⟩ := hn
    omega
  have hx : (⟨2 * b.val, hlt⟩ : Fin n) ∈ adjacentBlock b := by
    rw [mem_adjacentBlock]
    show 2 * b.val / 2 = b.val
    omega
  rw [h, mem_adjacentBlock] at hx
  have : 2 * b.val / 2 = b'.val := hx
  exact Fin.ext (by omega)

lemma compl_adjacentBlock_injective {n : ℕ} (hn : Even n) :
    Function.Injective (fun b : Fin (n / 2) => (Finset.univ \ adjacentBlock b : Finset (Fin n))) := by
  intro b b' h
  have h' : Finset.univ \ adjacentBlock b = Finset.univ \ adjacentBlock b' := h
  rw [← Finset.compl_eq_univ_sdiff, ← Finset.compl_eq_univ_sdiff, compl_inj_iff] at h'
  exact adjacentBlock_injective hn h'

lemma sparse_sum {n : ℕ} (hn : Even n) (I : Finset (Fin n)) (hI : Even I.card)
    (blk : Fin (n / 2) → Finset (Fin n)) (hinj : Function.Injective blk)
    (hchar : ∀ J : Finset (Fin n), J.card = I.card →
      (BlockClosed (J : Set (Fin n)) ↔ ∃ b, J = blk b))
    (hcard : ∀ b, (blk b).card = I.card) :
    pfAlt (omegaS n) omegaS_self I.card
        (fun i => variableMatrix F n n (I.orderEmbOfFin rfl i)) =
      ∑ b, variableMinor I (blk b) := by
  classical
  have := alt_expand (pfAlt (omegaS (R := MvPolynomial (Fin n × Fin n) F) n) omegaS_self I.card)
    ((variableMatrix F n n).submatrix (I.orderEmbOfFin rfl) id)
  have step : ∀ J ∈ Finset.powersetCard I.card (Finset.univ : Finset (Fin n)),
      (if h : J.card = I.card then
        (((variableMatrix F n n).submatrix (I.orderEmbOfFin rfl) id).submatrix id
          (J.orderEmbOfFin h)).det *
          pfAlt (omegaS (R := MvPolynomial (Fin n × Fin n) F) n) omegaS_self I.card
            (fun l => (Pi.single (J.orderEmbOfFin h l) (1 : MvPolynomial (Fin n × Fin n) F) :
              Fin n → MvPolynomial (Fin n × Fin n) F))
        else 0) = if BlockClosed (J : Set (Fin n)) then variableMinor I J else 0 := by
    intro J hJ
    have hJc : J.card = I.card := (Finset.mem_powersetCard.mp hJ).2
    rw [dif_pos hJc]
    obtain ⟨h1, h2⟩ := pfAlt_sparse_basis (R := MvPolynomial (Fin n × Fin n) F) n hn I.card hI
      (J.orderEmbOfFin hJc) (J.orderEmbOfFin hJc).strictMono
    rw [Finset.range_orderEmbOfFin] at h1 h2
    by_cases hc : BlockClosed (J : Set (Fin n))
    · rw [h1 hc, if_pos hc, mul_one]
      unfold variableMinor determinantMinor
      rw [dif_pos hJc]
      rfl
    · rw [h2 hc, if_neg hc, mul_zero]
  refine this.trans ((Finset.sum_congr rfl step).trans ?_)
  rw [← Finset.sum_filter]
  have hfilter : (Finset.powersetCard I.card (Finset.univ : Finset (Fin n))).filter
      (fun J : Finset (Fin n) => BlockClosed (J : Set (Fin n))) =
        ((Finset.univ : Finset (Fin (n / 2))).image blk : Finset (Finset (Fin n))) := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_image, Finset.mem_univ]
    constructor
    · rintro ⟨hJc, hc⟩
      obtain ⟨b, hb⟩ := (hchar J hJc).mp hc
      exact ⟨b, hb.symm⟩
    · rintro ⟨b, rfl⟩
      exact ⟨hcard b, (hchar _ (hcard b)).mpr ⟨b, rfl⟩⟩
  rw [hfilter, Finset.sum_image (fun x _ y _ h => hinj h)]

lemma omegaS_rows_two {m : ℕ} (hn : Even (m+2)) (r : Fin (m+1)) :
    omegaS (m+2) (variableMatrix F (m+2) (m+2) 0) (variableMatrix F (m+2) (m+2) r.succ) =
      ∑ b : Fin ((m+2) / 2),
        variableMinor (firstRowPair (r.succ : Fin (m+2))) (adjacentBlock b) := by
  have h := sparse_sum (F := F) hn (firstRowPair (r.succ : Fin (m+2)))
    (by rw [card_firstRowPair_succ]; decide)
    adjacentBlock (adjacentBlock_injective hn)
    (fun J hJ => closed_iff_two hn J (hJ.trans (card_firstRowPair_succ r)))
    (fun b => (card_adjacentBlock hn b).trans (card_firstRowPair_succ r).symm)
  rw [← h, pf_orderEmb _ _ _ 2 (card_firstRowPair_succ r), orderEmb_firstRowPair]
  refine (pf_two (omegaS (m+2)) omegaS_self _ _).symm.trans ?_
  congr 1
  funext i
  fin_cases i <;> rfl

lemma pfS_rows_compl {m : ℕ} (hn : Even (m+2)) (r : Fin (m+1)) :
    pfAlt (omegaS (m+2)) omegaS_self m
        (fun i => variableMatrix F (m+2) (m+2) (r.succAbove i).succ) =
      ∑ b : Fin ((m+2) / 2), variableMinor (Finset.univ \ firstRowPair (r.succ : Fin (m+2)))
        (Finset.univ \ adjacentBlock b) := by
  have hm : Even m := by
    obtain ⟨t, ht⟩ := hn
    exact ⟨t - 1, by omega⟩
  have h := sparse_sum (F := F) hn (Finset.univ \ firstRowPair (r.succ : Fin (m+2)))
    (by rw [card_compl_firstRowPair_succ]; exact hm)
    (fun b => Finset.univ \ adjacentBlock b) (compl_adjacentBlock_injective hn)
    (fun J hJ => closed_iff_compl_two hn (by omega) J
      (by rw [hJ, card_compl_firstRowPair_succ]; omega))
    (fun b => by
      rw [Finset.card_univ_sdiff, card_adjacentBlock hn, Fintype.card_fin,
        card_compl_firstRowPair_succ]
      omega)
  rw [← h, pf_orderEmb _ _ _ m (card_compl_firstRowPair_succ r), orderEmb_compl_firstRowPair]

theorem formula5 (j : ℕ) :
    determinantPolynomial F (2*j+2) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin (2*j+2) => r.val ≠ 0),
        MvPolynomial.C ((-1 : F) ^ (r.val + 1)) *
          (∑ b : Fin ((2*j+2) / 2), variableMinor (firstRowPair r) (adjacentBlock b)) *
          (∑ b : Fin ((2*j+2) / 2),
            variableMinor (Finset.univ \ firstRowPair r) (Finset.univ \ adjacentBlock b)) := by
  have hn : Even (2*j+2) := ⟨j+1, by ring⟩
  rw [det_decomp j (omegaS (2*j+2)) omegaS_self (pfS_id hn), sum_filter_succ]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fin.val_succ, C_sign, omegaS_rows_two hn r, pfS_rows_compl hn r]

end F4

end P2M_43b84564

theorem solution {F : Type*} [Field F] (n : ℕ) (hn : 3 ≤ n) (he : Even n) :
    (determinantPolynomial F n =
      ∑ r ∈ Finset.univ.filter (fun r : Fin n => r.val ≠ 0),
        MvPolynomial.C ((-1 : F) ^ (r.val + 1)) *
          sumColumnMinors (firstRowPair r) 2 *
          sumColumnMinors (Finset.univ \ firstRowPair r) (n - 2)) ∧
    (determinantPolynomial F n =
      ∑ r ∈ Finset.univ.filter (fun r : Fin n => r.val ≠ 0),
        MvPolynomial.C ((-1 : F) ^ (r.val + 1)) *
          (∑ b : Fin (n / 2), variableMinor (firstRowPair r) (adjacentBlock b)) *
          (∑ b : Fin (n / 2),
            variableMinor (Finset.univ \ firstRowPair r) (Finset.univ \ adjacentBlock b))) := by
  obtain ⟨r, hr⟩ := he
  obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 2 := ⟨r - 1, by omega⟩
  exact ⟨P2M_43b84564.formula4 j (by omega), P2M_43b84564.formula5 j⟩
