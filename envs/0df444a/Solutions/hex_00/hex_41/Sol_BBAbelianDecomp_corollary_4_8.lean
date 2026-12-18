-- Prove2me | solution 1 for BBAbelianDecomp.corollary_4_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:21:39.945786+00:00
-- url     : https://prove2.me/submissions/aaee22d5-2a67-4a03-b5db-fd9d36b87407

import Mathlib
import Definitions.hex_b7.hex_96.Def_BBAbelianDecomp_Character
import Theorems.hex_b9.hex_e7.Thm_BBAbelianDecomp_lemma_4_14

set_option autoImplicit false

noncomputable section

open BBAbelianDecomp Module

namespace C48

/-! ### From independent lattice vectors to a short integral basis (Lemma 4.19, `M = 1`) -/

section basis

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- integer vectors as rational vectors -/
def toQ : (ι → ℤ) →+ (ι → ℚ) := AddMonoidHom.compLeft (Int.castAddHom ℚ) ι

@[simp] lemma toQ_apply (x : ι → ℤ) (k : ι) : toQ x k = (x k : ℚ) := rfl

lemma toQ_injective : Function.Injective (toQ : (ι → ℤ) → (ι → ℚ)) := by
  intro x y h
  funext k
  have := congrFun h k
  simpa using this

lemma toQ_zsmul (z : ℤ) (x : ι → ℤ) : toQ (z • x) = (z : ℚ) • toQ x := by
  funext k; simp

variable {m : ℕ} (e : ι ≃ Fin m) (v : Fin m → ι → ℤ)
  (hli : LinearIndependent ℚ (fun j => toQ (v j)))

include e in
lemma card_eq_finrank : Fintype.card (Fin m) = Module.finrank ℚ (ι → ℚ) := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_congr e]

/-- the rational basis given by the independent vectors -/
def VB [NeZero m] : Basis (Fin m) ℚ (ι → ℚ) :=
  basisOfLinearIndependentOfCardEqFinrank hli (card_eq_finrank e)

/-- coordinates in that basis -/
def crd [NeZero m] (x : ι → ℤ) (j : Fin m) : ℚ := (VB e v hli).repr (toQ x) j

variable [NeZero m]

lemma VB_apply (j : Fin m) : VB e v hli j = toQ (v j) := by
  unfold VB; rw [coe_basisOfLinearIndependentOfCardEqFinrank]

lemma crd_add (x y : ι → ℤ) (j : Fin m) : crd e v hli (x + y) j = crd e v hli x j + crd e v hli y j := by
  unfold crd; rw [map_add, map_add, Finsupp.add_apply]

lemma crd_sub (x y : ι → ℤ) (j : Fin m) : crd e v hli (x - y) j = crd e v hli x j - crd e v hli y j := by
  unfold crd; rw [map_sub, map_sub, Finsupp.sub_apply]

lemma crd_zsmul (z : ℤ) (x : ι → ℤ) (j : Fin m) : crd e v hli (z • x) j = z * crd e v hli x j := by
  unfold crd; rw [toQ_zsmul, map_smul, Finsupp.smul_apply, smul_eq_mul]

lemma crd_zero (j : Fin m) : crd e v hli 0 j = 0 := by
  unfold crd; simp

lemma crd_v (k j : Fin m) : crd e v hli (v k) j = if j = k then 1 else 0 := by
  unfold crd
  rw [← VB_apply e v hli k, Basis.repr_self, Finsupp.single_apply]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; exact h2 h1.symm) | (exfalso; exact h1 h2.symm)

lemma crd_sum (s : Finset (Fin m)) (f : Fin m → ι → ℤ) (j : Fin m) :
    crd e v hli (∑ k ∈ s, f k) j = ∑ k ∈ s, crd e v hli (f k) j := by
  unfold crd; rw [map_sum, map_sum, Finsupp.finset_sum_apply]

lemma toQ_eq_sum (x : ι → ℤ) : toQ x = ∑ j, crd e v hli x j • toQ (v j) := by
  have := (VB e v hli).sum_repr (toQ x)
  rw [← this]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [VB_apply]
  rfl

lemma eq_zero_of_crd (x : ι → ℤ) (h : ∀ j, crd e v hli x j = 0) : x = 0 := by
  apply toQ_injective
  rw [toQ_eq_sum e v hli x, map_zero]
  exact Finset.sum_eq_zero fun j _ => by rw [h j, zero_smul]

/-- the Cramer matrix (columns `v`) -/
def Amat : Matrix ι ι ℤ := Matrix.of fun k j' => v (e j') k

/-- the determinant `Δ` -/
def Δ : ℤ := (Amat e v).det

include hli in
lemma Δ_ne_zero : Δ e v ≠ 0 := by
  have hcol : LinearIndependent ℚ ((Amat e v).map (Int.castRingHom ℚ)).col := by
    have h2 : ((Amat e v).map (Int.castRingHom ℚ)).col = fun j' => toQ (v (e j')) := by
      funext j' k; simp [Matrix.col, Amat]
    rw [h2]
    exact hli.comp e e.injective
  rw [Matrix.linearIndependent_cols_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at hcol
  have h3 : ((Amat e v).map (Int.castRingHom ℚ)).det = ((Δ e v : ℤ) : ℚ) := by
    unfold Δ; exact (RingHom.map_det (Int.castRingHom ℚ) (Amat e v)).symm
  rw [h3] at hcol
  intro h0
  rw [h0, Int.cast_zero] at hcol
  exact not_isUnit_zero hcol

/-- Cramer: `Δ · crd` is integral. -/
lemma crd_den (x : ι → ℤ) (j : Fin m) :
    ((Matrix.cramer (Amat e v) x (e.symm j) : ℤ) : ℚ) = (Δ e v : ℚ) * crd e v hli x j := by
  have hc := Matrix.mulVec_cramer (Amat e v) x
  set y := Matrix.cramer (Amat e v) x with hy
  have hsum : ∑ j : Fin m, ((y (e.symm j) : ℤ) : ℚ) • (VB e v hli) j = (Δ e v : ℚ) • toQ x := by
    funext k
    have hk := congrFun hc k
    simp only [Matrix.mulVec, dotProduct, Amat, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at hk
    simp only [Finset.sum_apply, Pi.smul_apply, VB_apply, toQ_apply, smul_eq_mul]
    have : ∑ j : Fin m, ((y (e.symm j) : ℤ) : ℚ) * ((v j k : ℤ) : ℚ) =
        ((∑ j' : ι, v (e j') k * y j' : ℤ) : ℚ) := by
      push_cast
      rw [← Equiv.sum_comp e.symm]
      refine Fintype.sum_congr _ _ fun j => ?_
      simp [mul_comm]
    rw [this, hk]
    unfold Δ Amat
    push_cast
    ring
  have := congrArg (fun z => (VB e v hli).repr z j) hsum
  simp only [Basis.repr_sum_self] at this
  rw [this, map_smul, Finsupp.smul_apply, smul_eq_mul]
  rfl

end basis

end C48

namespace C48

section basis2

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {m : ℕ} (e : ι ≃ Fin m) (v : Fin m → ι → ℤ)
  (hli : LinearIndependent ℚ (fun j => toQ (v j))) [NeZero m] (L : AddSubgroup (ι → ℤ))

/-- lattice vectors supported on the first `i` basis directions -/
def Lsub (i : ℕ) : Set (ι → ℤ) := {x | x ∈ L ∧ ∀ j : Fin m, i ≤ j.val → crd e v hli x j = 0}

/-- the integral values of `Δ · crd_j` on `Lsub (j+1)` -/
def Zset (j : Fin m) : Set ℤ :=
  {z | ∃ x, x ∈ Lsub e v hli L (j.val + 1) ∧ (z : ℚ) = Δ e v * crd e v hli x j}

variable (hvL : ∀ j, v j ∈ L)

include hvL in
lemma v_mem_Lsub (j : Fin m) : v j ∈ Lsub e v hli L (j.val + 1) := by
  refine ⟨hvL j, fun k hk => ?_⟩
  rw [crd_v, if_neg]
  intro h; rw [h] at hk; omega

lemma Lsub_sub {i : ℕ} {x y : ι → ℤ} (hx : x ∈ Lsub e v hli L i) (hy : y ∈ Lsub e v hli L i) :
    x - y ∈ Lsub e v hli L i :=
  ⟨L.sub_mem hx.1 hy.1, fun k hk => by rw [crd_sub, hx.2 k hk, hy.2 k hk, sub_zero]⟩

lemma Lsub_zsmul {i : ℕ} (z : ℤ) {x : ι → ℤ} (hx : x ∈ Lsub e v hli L i) :
    z • x ∈ Lsub e v hli L i :=
  ⟨L.zsmul_mem hx.1 z, fun k hk => by rw [crd_zsmul, hx.2 k hk, mul_zero]⟩

include hvL in
lemma natAbs_mem_Zset (j : Fin m) : ((Δ e v).natAbs : ℤ) ∈ Zset e v hli L j := by
  rcases Int.natAbs_eq (Δ e v) with h | h
  · refine ⟨v j, v_mem_Lsub e v hli L hvL j, ?_⟩
    rw [crd_v, if_pos rfl, mul_one, ← h]
  · refine ⟨(-1 : ℤ) • v j, Lsub_zsmul e v hli L (-1) (v_mem_Lsub e v hli L hvL j), ?_⟩
    rw [crd_zsmul, crd_v, if_pos rfl, mul_one]
    have : ((Δ e v).natAbs : ℤ) = -(Δ e v) := by omega
    rw [this]; push_cast; ring

include hvL in
lemma exists_pos_Zset (j : Fin m) : ∃ k : ℕ, 0 < k ∧ (k : ℤ) ∈ Zset e v hli L j :=
  ⟨(Δ e v).natAbs, Int.natAbs_pos.mpr (Δ_ne_zero e v hli), natAbs_mem_Zset e v hli L hvL j⟩

/-- the generator of `Zset j` -/
def ngen (j : Fin m) : ℕ := by
  classical
  exact Nat.find (exists_pos_Zset e v hli L hvL j)

lemma ngen_spec (j : Fin m) :
    0 < ngen e v hli L hvL j ∧ ((ngen e v hli L hvL j : ℕ) : ℤ) ∈ Zset e v hli L j := by
  classical
  unfold ngen
  exact Nat.find_spec (exists_pos_Zset e v hli L hvL j)

lemma ngen_min (j : Fin m) (k : ℕ) (hk : k < ngen e v hli L hvL j) :
    ¬ (0 < k ∧ (k : ℤ) ∈ Zset e v hli L j) := by
  classical
  unfold ngen at hk
  exact Nat.find_min (exists_pos_Zset e v hli L hvL j) hk

lemma Zset_sub (j : Fin m) {z₁ z₂ : ℤ} (h₁ : z₁ ∈ Zset e v hli L j) (h₂ : z₂ ∈ Zset e v hli L j) :
    z₁ - z₂ ∈ Zset e v hli L j := by
  obtain ⟨x₁, hx₁, e₁⟩ := h₁
  obtain ⟨x₂, hx₂, e₂⟩ := h₂
  refine ⟨x₁ - x₂, Lsub_sub e v hli L hx₁ hx₂, ?_⟩
  rw [crd_sub]; push_cast; rw [e₁, e₂]; ring

lemma Zset_zsmul (j : Fin m) (q : ℤ) {z : ℤ} (h : z ∈ Zset e v hli L j) :
    q * z ∈ Zset e v hli L j := by
  obtain ⟨x, hx, e₁⟩ := h
  refine ⟨q • x, Lsub_zsmul e v hli L q hx, ?_⟩
  rw [crd_zsmul]; push_cast; rw [e₁]; ring

lemma ngen_dvd (j : Fin m) {z : ℤ} (hz : z ∈ Zset e v hli L j) :
    ((ngen e v hli L hvL j : ℕ) : ℤ) ∣ z := by
  obtain ⟨hpos, hmem⟩ := ngen_spec e v hli L hvL j
  set n := ngen e v hli L hvL j with hn
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hpos
  have hr : z % n ∈ Zset e v hli L j := by
    have : z % n = z - (z / n) * n := by rw [Int.emod_def]; ring
    rw [this]
    exact Zset_sub e v hli L j hz (Zset_zsmul e v hli L j _ hmem)
  have h0 : 0 ≤ z % n := Int.emod_nonneg _ hn0.ne'
  have h1 : z % n < n := Int.emod_lt_of_pos _ hn0
  by_contra hnd
  have hne : z % n ≠ 0 := fun h => hnd (Int.dvd_of_emod_eq_zero h)
  have hpos' : 0 < (z % n).toNat := by omega
  have hlt : (z % n).toNat < n := by omega
  apply ngen_min e v hli L hvL j _ hlt
  refine ⟨hpos', ?_⟩
  rw [Int.toNat_of_nonneg h0]; exact hr

/-- a lattice vector realising the generator -/
def xsel (j : Fin m) : ι → ℤ := (ngen_spec e v hli L hvL j).2.choose

lemma xsel_spec (j : Fin m) : xsel e v hli L hvL j ∈ Lsub e v hli L (j.val + 1) ∧
    (((ngen e v hli L hvL j : ℕ) : ℤ) : ℚ) = Δ e v * crd e v hli (xsel e v hli L hvL j) j :=
  (ngen_spec e v hli L hvL j).2.choose_spec

/-- the reduced basis vector -/
def bvec (j : Fin m) : ι → ℤ :=
  xsel e v hli L hvL j - ∑ k : Fin m, (if k < j then ⌊crd e v hli (xsel e v hli L hvL j) k⌋ else 0) • v k

lemma crd_bvec (j k : Fin m) : crd e v hli (bvec e v hli L hvL j) k =
    crd e v hli (xsel e v hli L hvL j) k -
      (if k < j then (⌊crd e v hli (xsel e v hli L hvL j) k⌋ : ℚ) else 0) := by
  unfold bvec
  rw [crd_sub, crd_sum]
  congr 1
  simp_rw [crd_zsmul, crd_v]
  rw [Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'
    rw [if_neg (Ne.symm hk'), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end basis2

end C48

namespace C48

section basis3

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {m : ℕ} (e : ι ≃ Fin m) (v : Fin m → ι → ℤ)
  (hli : LinearIndependent ℚ (fun j => toQ (v j))) [NeZero m] (L : AddSubgroup (ι → ℤ))
  (hvL : ∀ j, v j ∈ L)

lemma crd_bvec_self (j : Fin m) :
    (((ngen e v hli L hvL j : ℕ) : ℤ) : ℚ) = Δ e v * crd e v hli (bvec e v hli L hvL j) j := by
  rw [crd_bvec, if_neg (lt_irrefl _), sub_zero]
  exact (xsel_spec e v hli L hvL j).2

lemma crd_bvec_high (j k : Fin m) (hk : j < k) : crd e v hli (bvec e v hli L hvL j) k = 0 := by
  rw [crd_bvec, if_neg (not_lt.mpr hk.le), sub_zero]
  exact (xsel_spec e v hli L hvL j).1.2 k (Fin.lt_def.mp hk)

lemma bvec_mem (j : Fin m) : bvec e v hli L hvL j ∈ L := by
  unfold bvec
  refine L.sub_mem (xsel_spec e v hli L hvL j).1.1 (L.sum_mem fun k _ => L.zsmul_mem (hvL k) _)

lemma abs_crd_bvec_le (j k : Fin m) : |crd e v hli (bvec e v hli L hvL j) k| ≤ 1 := by
  rcases lt_trichotomy k j with h | h | h
  · rw [crd_bvec, if_pos h]
    have h0 := Int.fract_nonneg (crd e v hli (xsel e v hli L hvL j) k)
    have h1 := Int.fract_lt_one (crd e v hli (xsel e v hli L hvL j) k)
    unfold Int.fract at h0 h1
    rw [abs_le]; constructor <;> linarith
  · subst h
    have hs := crd_bvec_self e v hli L hvL k
    have hΔ := Δ_ne_zero e v hli
    have hdvd : ((ngen e v hli L hvL k : ℕ) : ℤ) ∣ ((Δ e v).natAbs : ℤ) :=
      ngen_dvd e v hli L hvL k (natAbs_mem_Zset e v hli L hvL k)
    have hle : ((ngen e v hli L hvL k : ℕ) : ℤ) ≤ ((Δ e v).natAbs : ℤ) :=
      Int.le_of_dvd (by have := Int.natAbs_pos.mpr hΔ; omega) hdvd
    have hΔq : (0 : ℚ) < |(Δ e v : ℚ)| := by
      rw [abs_pos]; exact_mod_cast hΔ
    have habs : |(Δ e v : ℚ)| = (((Δ e v).natAbs : ℤ) : ℚ) := by
      rw [Int.natCast_natAbs, Int.cast_abs]
    have hle' : (((ngen e v hli L hvL k : ℕ) : ℤ) : ℚ) ≤ |(Δ e v : ℚ)| := by
      rw [habs]; exact_mod_cast hle
    rw [hs] at hle'
    have h2 : |(Δ e v : ℚ) * crd e v hli (bvec e v hli L hvL k) k| ≤ |(Δ e v : ℚ)| := by
      rw [abs_of_nonneg (by rw [← hs]; positivity)]; exact hle'
    rw [abs_mul] at h2
    have : |(Δ e v : ℚ)| * |crd e v hli (bvec e v hli L hvL k) k| ≤ |(Δ e v : ℚ)| * 1 := by
      linarith
    exact le_of_mul_le_mul_left this hΔq
  · rw [crd_bvec_high e v hli L hvL j k h]; simp

/-- the reduced vectors span every `Lsub i` -/
lemma Lsub_le_span (i : ℕ) (hi : i ≤ m) :
    ∀ x ∈ Lsub e v hli L i, x ∈ Submodule.span ℤ (Set.range (bvec e v hli L hvL)) := by
  induction i with
  | zero =>
    intro x hx
    have : x = 0 := eq_zero_of_crd e v hli x fun j => hx.2 j (Nat.zero_le _)
    rw [this]; exact Submodule.zero_mem _
  | succ i ih =>
    intro x hx
    set j : Fin m := ⟨i, by omega⟩ with hj
    set z := Matrix.cramer (Amat e v) x (e.symm j) with hz
    have hzq := crd_den e v hli x j
    rw [← hz] at hzq
    have hzZ : z ∈ Zset e v hli L j := ⟨x, hx, hzq⟩
    obtain ⟨q, hq⟩ := ngen_dvd e v hli L hvL j hzZ
    have hx' : x - q • bvec e v hli L hvL j ∈ Lsub e v hli L i := by
      refine ⟨L.sub_mem hx.1 (L.zsmul_mem (bvec_mem e v hli L hvL j) q), fun k hk => ?_⟩
      rw [crd_sub, crd_zsmul]
      rcases Nat.lt_or_ge i k.val with h | h
      · rw [hx.2 k h, crd_bvec_high e v hli L hvL j k (by rw [Fin.lt_def]; exact h)]; ring
      · have hkj : k = j := by ext; simp [hj]; omega
        subst hkj
        have hs := crd_bvec_self e v hli L hvL j
        have hΔ : (Δ e v : ℚ) ≠ 0 := by exact_mod_cast Δ_ne_zero e v hli
        have : (Δ e v : ℚ) * (crd e v hli x j - q * crd e v hli (bvec e v hli L hvL j) j) = 0 := by
          rw [mul_sub, ← hzq, mul_left_comm, ← hs, hq]; push_cast; ring
        rcases mul_eq_zero.mp this with h0 | h0
        · exact absurd h0 hΔ
        · exact h0
    have := ih (by omega) _ hx'
    have hsum : x = (x - q • bvec e v hli L hvL j) + q • bvec e v hli L hvL j := by abel
    rw [hsum]
    exact Submodule.add_mem _ this (Submodule.smul_mem _ q (Submodule.subset_span ⟨j, rfl⟩))

lemma span_eq : Submodule.span ℤ (Set.range (bvec e v hli L hvL)) = L.toIntSubmodule := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact bvec_mem e v hli L hvL j
  · intro x hx
    exact Lsub_le_span e v hli L hvL m le_rfl x ⟨hx, fun j hj => absurd j.isLt (by omega)⟩

end basis3

end C48

namespace C48

section basis4

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {m : ℕ} (e : ι ≃ Fin m) (v : Fin m → ι → ℤ)
  (hli : LinearIndependent ℚ (fun j => toQ (v j))) [NeZero m] (L : AddSubgroup (ι → ℤ))
  (hvL : ∀ j, v j ∈ L)

lemma bvec_linIndep : LinearIndependent ℤ (bvec e v hli L hvL) := by
  have hspan : ⊤ ≤ Submodule.span ℚ (Set.range (fun j => toQ (bvec e v hli L hvL j))) := by
    rw [← (VB e v hli).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [VB_apply]
    have h1 : v j ∈ Submodule.span ℤ (Set.range (bvec e v hli L hvL)) := by
      rw [span_eq e v hli L hvL]; exact hvL j
    have h2 : toQ (v j) ∈ Submodule.span ℤ (Set.range (fun j => toQ (bvec e v hli L hvL j))) := by
      have := Submodule.mem_map_of_mem (f := (toQ : (ι → ℤ) →+ (ι → ℚ)).toIntLinearMap) h1
      rw [Submodule.map_span, ← Set.range_comp] at this
      exact this
    exact Submodule.span_le_restrictScalars ℤ ℚ _ h2
  have hQ := linearIndependent_of_top_le_span_of_card_eq_finrank hspan (card_eq_finrank e)
  have hZ : LinearIndependent ℤ (fun j => toQ (bvec e v hli L hvL j)) := hQ.restrict_scalars' ℤ
  exact LinearIndependent.of_comp ((toQ : (ι → ℤ) →+ (ι → ℚ)).toIntLinearMap) hZ

lemma bvec_entry_le (h : ℝ) (hvh : ∀ k t, |((v k t : ℤ) : ℝ)| ≤ h) (j : Fin m) (t : ι) :
    |((bvec e v hli L hvL j t : ℤ) : ℝ)| ≤ m * h := by
  have hq := congrFun (toQ_eq_sum e v hli (bvec e v hli L hvL j)) t
  simp only [toQ_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hq
  have hr : ((bvec e v hli L hvL j t : ℤ) : ℝ) =
      ∑ k, ((crd e v hli (bvec e v hli L hvL j) k : ℚ) : ℝ) * ((v k t : ℤ) : ℝ) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hq
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] at this
    exact this
  rw [hr]
  calc |∑ k, ((crd e v hli (bvec e v hli L hvL j) k : ℚ) : ℝ) * ((v k t : ℤ) : ℝ)|
      ≤ ∑ k, |((crd e v hli (bvec e v hli L hvL j) k : ℚ) : ℝ) * ((v k t : ℤ) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin m, h := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul]
        have h1 : |((crd e v hli (bvec e v hli L hvL j) k : ℚ) : ℝ)| ≤ 1 := by
          have := abs_crd_bvec_le e v hli L hvL j k
          rw [← Rat.cast_abs]; exact_mod_cast this
        have h2 := hvh k t
        calc |((crd e v hli (bvec e v hli L hvL j) k : ℚ) : ℝ)| * |((v k t : ℤ) : ℝ)|
            ≤ 1 * |((v k t : ℤ) : ℝ)| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          _ ≤ h := by linarith
    _ = m * h := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

include e hli hvL in
/-- **Lemma 4.19** (`M = 1`): `m` independent lattice vectors in `[−h, h]^m` give an integral
basis with Euclidean norms at most `m √m h`. -/
theorem short_basis_of_indep (h : ℝ) (hh : 0 ≤ h) (hvh : ∀ k t, |((v k t : ℤ) : ℝ)| ≤ h) :
    ∃ b : ι → ι → ℤ, IsIntegralBasis L b ∧ ∀ j, l2Z (b j) ≤ m * h * Real.sqrt m := by
  refine ⟨fun i => bvec e v hli L hvL (e i), ⟨?_, ?_⟩, ?_⟩
  · exact (bvec_linIndep e v hli L hvL).comp e e.injective
  · have : Set.range (fun i => bvec e v hli L hvL (e i)) = Set.range (bvec e v hli L hvL) :=
      (e.surjective.range_comp (bvec e v hli L hvL))
    rw [this, span_eq e v hli L hvL]
  · intro i
    unfold l2Z l2
    have hcard : (Fintype.card ι : ℝ) = m := by rw [Fintype.card_congr e, Fintype.card_fin]
    have hb : ∀ t, ((bvec e v hli L hvL (e i) t : ℤ) : ℝ) ^ 2 ≤ (m * h) ^ 2 := by
      intro t
      have := bvec_entry_le e v hli L hvL h hvh (e i) t
      have h0 : 0 ≤ (m : ℝ) * h := by positivity
      calc ((bvec e v hli L hvL (e i) t : ℤ) : ℝ) ^ 2 = |((bvec e v hli L hvL (e i) t : ℤ) : ℝ)| ^ 2 :=
            (sq_abs _).symm
        _ ≤ (m * h) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
    calc Real.sqrt (∑ t, ((bvec e v hli L hvL (e i) t : ℤ) : ℝ) ^ 2)
        ≤ Real.sqrt (∑ _t : ι, ((m : ℝ) * h) ^ 2) := Real.sqrt_le_sqrt (Finset.sum_le_sum fun t _ => hb t)
      _ = m * h * Real.sqrt m := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by positivity)]
        ring

end basis4

end C48

namespace C48

section hyper

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- the cube index of a point at scale `h0`, clamped to `k - 1` -/
def idx (h0 k : ℕ) (p : ι → ℤ) : ι → ℤ := fun i => min (p i / (h0 : ℤ)) ((k : ℤ) - 1)

lemma mem_box_iff (h : ℕ) (p : ι → ℤ) : p ∈ box ι h ↔ ∀ i, -(h : ℤ) ≤ p i ∧ p i ≤ h := by
  unfold box; simp [Fintype.mem_piFinset, Finset.mem_Icc]

/-- two points of the big box with equal cube index differ by at most `h0` in that coordinate -/
lemma idx_eq_close (h0 k : ℕ) (hh0 : 1 ≤ h0) (p q : ι → ℤ) (hp : p ∈ box ι (k * h0))
    (hq : q ∈ box ι (k * h0)) (i : ι) (he : idx h0 k p i = idx h0 k q i) : |p i - q i| ≤ h0 := by
  rw [mem_box_iff] at hp hq
  have hp1 := hp i; have hq1 := hq i
  unfold idx at he
  have h0z : (0 : ℤ) < h0 := by exact_mod_cast hh0
  -- `c * h0 ≤ x ≤ (c+1) * h0` with `c` the clamped index
  have key : ∀ x : ℤ, -((k * h0 : ℕ) : ℤ) ≤ x → x ≤ ((k * h0 : ℕ) : ℤ) →
      min (x / h0) ((k : ℤ) - 1) * h0 ≤ x ∧ x ≤ (min (x / h0) ((k : ℤ) - 1) + 1) * h0 := by
    intro x hx1 hx2
    have hd1 := Int.ediv_mul_le x h0z.ne'
    have hd2 : x < (x / h0 + 1) * h0 := by
      have := Int.lt_ediv_add_one_mul_self x h0z; linarith
    rcases le_total (x / h0) ((k : ℤ) - 1) with hc | hc
    · rw [min_eq_left hc]; constructor <;> linarith
    · rw [min_eq_right hc]
      push_cast at hx2
      constructor
      · nlinarith
      · nlinarith
  obtain ⟨a1, a2⟩ := key (p i) hp1.1 hp1.2
  obtain ⟨b1, b2⟩ := key (q i) hq1.1 hq1.2
  rw [he] at a1 a2
  rw [abs_le]; constructor <;> nlinarith

/-- the index stays in `[-k, k-1]` -/
lemma idx_range (h0 k : ℕ) (hh0 : 1 ≤ h0) (hk : 1 ≤ k) (p : ι → ℤ) (hp : p ∈ box ι (k * h0)) (i : ι) :
    -(k : ℤ) ≤ idx h0 k p i ∧ idx h0 k p i ≤ (k : ℤ) - 1 := by
  rw [mem_box_iff] at hp
  have h0z : (0 : ℤ) < h0 := by exact_mod_cast hh0
  unfold idx
  refine ⟨?_, min_le_right _ _⟩
  apply le_min _ (by omega)
  have h1 := (hp i).1
  push_cast at h1
  rw [Int.le_ediv_iff_mul_le h0z]
  nlinarith

/-- floor quotients of points at distance `≤ t h0` differ by at most `t` -/
lemma ediv_close (h0 : ℕ) (hh0 : 1 ≤ h0) (t : ℕ) (x y : ℤ) (hxy : |x - y| ≤ t * h0) :
    |x / (h0 : ℤ) - y / (h0 : ℤ)| ≤ t := by
  have h0z : (0 : ℤ) < h0 := by exact_mod_cast hh0
  have hx1 := Int.ediv_mul_le x h0z.ne'
  have hx2 := Int.lt_ediv_add_one_mul_self x h0z
  have hy1 := Int.ediv_mul_le y h0z.ne'
  have hy2 := Int.lt_ediv_add_one_mul_self y h0z
  rw [abs_le] at hxy ⊢
  constructor
  · by_contra hc
    push_neg at hc
    have : (x / h0 + t + 1) * h0 ≤ y / h0 * h0 := by
      have : x / h0 + t + 1 ≤ y / h0 := by omega
      exact Int.mul_le_mul_of_nonneg_right this h0z.le
    nlinarith
  · by_contra hc
    push_neg at hc
    have : (y / h0 + t + 1) * h0 ≤ x / h0 * h0 := by
      have : y / h0 + t + 1 ≤ x / h0 := by omega
      exact Int.mul_le_mul_of_nonneg_right this h0z.le
    nlinarith

end hyper

end C48

namespace C48

section hyper2

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma min_close (a b K : ℤ) : |min a K - min b K| ≤ |a - b| := by
  calc |min a K - min b K| ≤ max |a - b| |K - K| := abs_min_sub_min_le_max _ _ _ _
    _ = |a - b| := by simp

open Classical in
/-- the points of the big box on a hyperplane: at most `(2m-1)(2k)^{m-1}` small boxes' worth -/
theorem hyper_count (Λ : AddSubgroup (ι → ℤ)) (h0 k : ℕ) (hh0 : 1 ≤ h0) (hk : 1 ≤ k)
    (a : ι → ℚ) (ha : a ≠ 0) :
    ((box ι (k * h0)).filter (fun p => p ∈ Λ ∧ ∑ i, a i * (p i : ℚ) = 0)).card ≤
      (2 * Fintype.card ι - 1) * (2 * k) ^ (Fintype.card ι - 1) *
        ((box ι h0).filter (fun p => p ∈ Λ)).card := by
  classical
  set P := (box ι (k * h0)).filter (fun p => p ∈ Λ ∧ ∑ i, a i * (p i : ℚ) = 0) with hP
  set N0 := ((box ι h0).filter (fun p => p ∈ Λ)).card with hN0
  set C := P.image (idx h0 k) with hC
  set m := Fintype.card ι with hm
  -- step 1: fibers of the cube index
  have step1 : P.card ≤ N0 * C.card := by
    apply Finset.card_le_mul_card_image
    intro c _
    rcases (P.filter fun x => idx h0 k x = c).eq_empty_or_nonempty with he | ⟨p0, hp0⟩
    · rw [he]; simp
    · apply Finset.card_le_card_of_injOn (fun p => p - p0)
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hp0' := Finset.mem_filter.mp hp0
        have hpP := Finset.mem_filter.mp hp'.1
        have hp0P := Finset.mem_filter.mp hp0'.1
        refine Finset.mem_filter.mpr ⟨?_, Λ.sub_mem hpP.2.1 hp0P.2.1⟩
        rw [mem_box_iff]
        intro i
        have := idx_eq_close h0 k hh0 p p0 hpP.1 hp0P.1 i (by rw [hp'.2, hp0'.2])
        rw [abs_le] at this
        simp only [Pi.sub_apply]
        constructor <;> linarith [this.1, this.2]
      · intro p _ q _ hpq
        simpa using hpq
  -- step 2: the indices
  have hne : ∃ i, a i ≠ 0 := by
    by_contra hcon; push_neg at hcon; exact ha (funext hcon)
  obtain ⟨i0, hi0⟩ := hne
  haveI : Nonempty ι := ⟨i0⟩
  obtain ⟨r, -, hr⟩ := Finset.exists_max_image Finset.univ (fun i => |a i|) ⟨i0, Finset.mem_univ _⟩
  have har : 0 < |a r| := lt_of_lt_of_le (abs_pos.mpr hi0) (hr i0 (Finset.mem_univ _))
  set π' : (ι → ℤ) → (ι → ℤ) := fun c => Function.update c r 0 with hπ
  have step2 : C.card ≤ (2 * m - 1) * (C.image π').card := by
    apply Finset.card_le_mul_card_image
    intro c' _
    rcases (C.filter fun x => π' x = c').eq_empty_or_nonempty with he | ⟨c0, hc0⟩
    · rw [he]; simp
    · have hIcc : (Finset.Icc (-((m : ℤ) - 1)) ((m : ℤ) - 1)).card = 2 * m - 1 := by
        rw [Int.card_Icc]; omega
      rw [← hIcc]
      apply Finset.card_le_card_of_injOn (fun c => c r - c0 r)
      · intro c hc
        obtain ⟨hcC, hpc⟩ := Finset.mem_filter.mp hc
        obtain ⟨hc0C, hp0c⟩ := Finset.mem_filter.mp hc0
        obtain ⟨p, hpP', rfl⟩ := Finset.mem_image.mp hcC
        obtain ⟨p0, hp0P', rfl⟩ := Finset.mem_image.mp hc0C
        have hpP := Finset.mem_filter.mp hpP'
        have hp0P := Finset.mem_filter.mp hp0P'
        -- off `r` the indices agree
        have hoff : ∀ i, i ≠ r → idx h0 k p i = idx h0 k p0 i := by
          intro i hi
          have := congrFun (hpc.trans hp0c.symm) i
          simpa [hπ, Function.update_of_ne hi] using this
        have hclose : ∀ i, i ≠ r → |p i - p0 i| ≤ h0 := fun i hi =>
          idx_eq_close h0 k hh0 p p0 hpP.1 hp0P.1 i (hoff i hi)
        -- the hyperplane forces the `r`-coordinates to be close
        have hsum : ∑ i, a i * ((p i : ℚ) - p0 i) = 0 := by
          rw [show ∑ i, a i * ((p i : ℚ) - p0 i) = ∑ i, a i * (p i : ℚ) - ∑ i, a i * (p0 i : ℚ) by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring]
          rw [hpP.2.2, hp0P.2.2, sub_zero]
        have hsplit := Finset.add_sum_erase Finset.univ (fun i => a i * ((p i : ℚ) - p0 i))
          (Finset.mem_univ r)
        rw [hsum] at hsplit
        have hbound : |a r * ((p r : ℚ) - p0 r)| ≤ (m - 1) * (|a r| * h0) := by
          have he2 : a r * ((p r : ℚ) - p0 r) =
              -∑ i ∈ Finset.univ.erase r, a i * ((p i : ℚ) - p0 i) := by linarith
          rw [he2, abs_neg]
          calc |∑ i ∈ Finset.univ.erase r, a i * ((p i : ℚ) - p0 i)|
              ≤ ∑ i ∈ Finset.univ.erase r, |a i * ((p i : ℚ) - p0 i)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i ∈ Finset.univ.erase r, |a r| * (h0 : ℚ) := by
                refine Finset.sum_le_sum fun i hi => ?_
                rw [abs_mul]
                have hi' : i ≠ r := Finset.ne_of_mem_erase hi
                have h1 := hr i (Finset.mem_univ _)
                have h2 : |(p i : ℚ) - p0 i| ≤ h0 := by
                  have := hclose i hi'
                  rw [← Int.cast_sub, ← Int.cast_abs]; exact_mod_cast this
                exact mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)
            _ = (m - 1) * (|a r| * h0) := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                  nsmul_eq_mul, ← hm]
                have : 1 ≤ m := Fintype.card_pos
                push_cast [Nat.cast_sub this]
                ring
        have hpr : |(p r : ℚ) - p0 r| ≤ (m - 1) * h0 := by
          rw [abs_mul] at hbound
          have : |a r| * |(p r : ℚ) - p0 r| ≤ |a r| * ((m - 1) * h0) := by linarith
          exact le_of_mul_le_mul_left this har
        have hprz : |p r - p0 r| ≤ ((m - 1 : ℕ) : ℤ) * h0 := by
          have : 1 ≤ m := Fintype.card_pos
          have h3 : ((|p r - p0 r| : ℤ) : ℚ) ≤ (((m - 1 : ℕ) : ℤ) * h0 : ℤ) := by
            push_cast [Nat.cast_sub this]
            rw [← Int.cast_sub] at hpr
            simpa using hpr
          exact_mod_cast h3
        have hq := ediv_close h0 hh0 (m - 1) (p r) (p0 r) (by exact_mod_cast hprz)
        have hmin := min_close (p r / (h0 : ℤ)) (p0 r / (h0 : ℤ)) ((k : ℤ) - 1)
        have hfin : |idx h0 k p r - idx h0 k p0 r| ≤ ((m - 1 : ℕ) : ℤ) := by
          unfold idx; exact le_trans hmin hq
        have : 1 ≤ m := Fintype.card_pos
        simp only [Finset.mem_coe, Finset.mem_Icc]
        rw [abs_le] at hfin
        push_cast [Nat.cast_sub this] at hfin
        constructor <;> linarith [hfin.1, hfin.2]
      · intro c hc c'' hc'' heq
        have hc := Finset.mem_filter.mp hc
        have hc'' := Finset.mem_filter.mp hc''
        simp only at heq
        have hr' : c r = c'' r := by linarith
        funext i
        by_cases hi : i = r
        · rw [hi]; exact hr'
        · have := congrFun (hc.2.trans hc''.2.symm) i
          simpa [hπ, Function.update_of_ne hi] using this
  have step3 : (C.image π').card ≤ (2 * k) ^ (m - 1) := by
    have hsub : C.image π' ⊆ Fintype.piFinset (fun i : ι =>
        if i = r then ({0} : Finset ℤ) else Finset.Icc (-(k : ℤ)) ((k : ℤ) - 1)) := by
      intro c' hc'
      simp only [Finset.mem_image, hC] at hc'
      obtain ⟨c, ⟨p, hp, rfl⟩, rfl⟩ := hc'
      rw [Fintype.mem_piFinset]
      intro i
      by_cases hi : i = r
      · subst hi; simp [hπ]
      · simp only [hπ, if_neg hi, Function.update_of_ne hi, Finset.mem_Icc]
        exact idx_range h0 k hh0 hk p (Finset.mem_filter.mp hp).1 i
    refine le_trans (Finset.card_le_card hsub) ?_
    rw [Fintype.card_piFinset]
    have : ∀ i : ι, ((if i = r then ({0} : Finset ℤ) else Finset.Icc (-(k : ℤ)) ((k : ℤ) - 1)).card)
        = if i = r then 1 else 2 * k := by
      intro i
      split_ifs
      · simp
      · rw [Int.card_Icc]; omega
    simp_rw [this]
    have hcf : (Finset.univ.filter (fun i : ι => ¬ i = r)).card = m - 1 := by
      rw [Finset.filter_ne' Finset.univ r, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, hcf]
  calc P.card ≤ N0 * C.card := step1
    _ ≤ N0 * ((2 * m - 1) * (2 * k) ^ (m - 1)) := by
        apply Nat.mul_le_mul_left
        calc C.card ≤ (2 * m - 1) * (C.image π').card := step2
          _ ≤ (2 * m - 1) * (2 * k) ^ (m - 1) := Nat.mul_le_mul_left _ step3
    _ = (2 * m - 1) * (2 * k) ^ (m - 1) * N0 := by ring

end hyper2

end C48

namespace C48

section indep

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
/-- **Two-scale criterion** (Lemma 4.18): if the big box holds more lattice points than the
hyperplane bound allows, it contains `m` linearly independent lattice vectors. -/
theorem indep_of_count {m : ℕ} (e : ι ≃ Fin m) [NeZero m] (Λ : AddSubgroup (ι → ℤ)) (h0 k : ℕ)
    (hh0 : 1 ≤ h0) (hk : 1 ≤ k)
    (hcount : (2 * m - 1) * (2 * k) ^ (m - 1) * ((box ι h0).filter (fun p => p ∈ Λ)).card <
      ((box ι (k * h0)).filter (fun p => p ∈ Λ)).card) :
    ∃ v : Fin m → ι → ℤ, (∀ j, v j ∈ Λ) ∧ (∀ j, v j ∈ box ι (k * h0)) ∧
      LinearIndependent ℚ (fun j => toQ (v j)) := by
  set S := (box ι (k * h0)).filter (fun p => p ∈ Λ) with hS
  set S' : Set (ι → ℚ) := toQ '' (S : Set (ι → ℤ)) with hS'
  have hcardι : Fintype.card ι = m := by rw [Fintype.card_congr e, Fintype.card_fin]
  have hspan : Submodule.span ℚ S' = ⊤ := by
    by_contra hne
    have hlt : Submodule.span ℚ S' < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨f, hf0, hfmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
    set a : ι → ℚ := fun i => f (fun j => if i = j then 1 else 0) with ha_def
    have hfa : ∀ x, f x = ∑ i, a i * x i := by
      intro x
      rw [LinearMap.pi_apply_eq_sum_univ f x]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_eq_mul, mul_comm]
    have ha : a ≠ 0 := by
      intro h
      apply hf0
      refine LinearMap.ext fun x => ?_
      rw [hfa]
      simp [h]
    have hvan : ∀ p ∈ S, ∑ i, a i * (p i : ℚ) = 0 := by
      intro p hp
      have hmem : toQ p ∈ Submodule.span ℚ S' := Submodule.subset_span ⟨p, hp, rfl⟩
      have h1 : f (toQ p) = 0 := by
        have := Submodule.mem_map_of_mem (f := f) hmem
        rw [hfmap] at this
        exact (Submodule.mem_bot ℚ).mp this
      rw [hfa] at h1
      simpa using h1
    have hsub : S ⊆ (box ι (k * h0)).filter (fun p => p ∈ Λ ∧ ∑ i, a i * (p i : ℚ) = 0) := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hp'.1, hp'.2, hvan p hp⟩
    have := le_trans (Finset.card_le_card hsub) (hyper_count Λ h0 k hh0 hk a ha)
    rw [hcardι] at this
    omega
  obtain ⟨t, hts, htspan, htli⟩ := exists_linearIndependent ℚ S'
  have htfin : t.Finite := ((S.finite_toSet).image toQ).subset hts
  haveI : Fintype t := htfin.fintype
  have hcardt : Fintype.card t = m := by
    have hb := Module.Basis.mk htli (by rw [Subtype.range_coe, htspan, hspan])
    have := Module.finrank_eq_card_basis hb
    rw [Module.finrank_fintype_fun_eq_card, hcardι] at this
    exact this.symm
  let eqv : t ≃ Fin m := Fintype.equivFinOfCardEq hcardt
  have hpre : ∀ j : Fin m, ∃ p, p ∈ S ∧ toQ p = ((eqv.symm j : t) : ι → ℚ) := by
    intro j
    obtain ⟨p, hp, hpe⟩ := hts (eqv.symm j).2
    exact ⟨p, hp, hpe⟩
  choose v hvS hvq using hpre
  refine ⟨v, fun j => (Finset.mem_filter.mp (hvS j)).2, fun j => (Finset.mem_filter.mp (hvS j)).1, ?_⟩
  have : (fun j => toQ (v j)) = (fun j => ((eqv.symm j : t) : ι → ℚ)) := funext hvq
  rw [this]
  exact htli.comp eqv.symm eqv.symm.injective

end indep

end C48

namespace C48

section charsum

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]

/-- `f_χ(x) = Σ_{|v| ≤ h} χ(x)^v` -/
def fchi (χ : AddChar A ℂ) (h : ℕ) (x : A) : ℂ := ∑ v ∈ Finset.Icc (-(h : ℤ)) h, χ x ^ v

lemma norm_chi (χ : AddChar A ℂ) (x : A) : ‖χ x‖ = 1 := AddChar.norm_apply χ x

lemma chi_ne_zero (χ : AddChar A ℂ) (x : A) : χ x ≠ 0 := by
  intro h; have := norm_chi χ x; rw [h, norm_zero] at this; exact zero_ne_one this

lemma norm_fchi_le (χ : AddChar A ℂ) (h : ℕ) (x : A) : ‖fchi χ h x‖ ≤ 2 * h + 1 := by
  unfold fchi
  calc ‖∑ v ∈ Finset.Icc (-(h : ℤ)) h, χ x ^ v‖ ≤ ∑ v ∈ Finset.Icc (-(h : ℤ)) h, ‖χ x ^ v‖ :=
        norm_sum_le _ _
    _ = ∑ _v ∈ Finset.Icc (-(h : ℤ)) h, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [norm_zpow, norm_chi, one_zpow]
    _ = 2 * h + 1 := by
        rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
        have : (h : ℤ) + 1 - -(h : ℤ) = 2 * h + 1 := by ring
        rw [this]
        norm_cast

/-- residue-class count in a symmetric interval -/
lemma count_residue (o : ℕ) (ho : 1 ≤ o) (h : ℕ) (u : ℤ) :
    (((Finset.Icc (-(h : ℤ)) h).filter (fun v => (o : ℤ) ∣ u - v)).card : ℝ) ≤ 2 * h / o + 1 := by
  set T := (Finset.Icc (-(h : ℤ)) h).filter (fun v => (o : ℤ) ∣ u - v) with hT
  have ho' : (0 : ℤ) < o := by exact_mod_cast ho
  have hinj : Set.InjOn (fun v : ℤ => (v + h) / (o : ℤ)) T := by
    intro v hv v' hv' heq
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq, hT] at hv hv'
    simp only at heq
    have h1 := Int.ediv_mul_le (v + h) ho'.ne'
    have h2 := Int.lt_ediv_add_one_mul_self (v + h) ho'
    have h3 := Int.ediv_mul_le (v' + h) ho'.ne'
    have h4 := Int.lt_ediv_add_one_mul_self (v' + h) ho'
    rw [heq] at h1 h2
    have hd : (o : ℤ) ∣ v - v' := by
      have := dvd_sub hv'.2 hv.2
      have e : u - v' - (u - v) = v - v' := by ring
      rwa [e] at this
    obtain ⟨q, hq⟩ := hd
    have hlt : |v - v'| < o := by
      rw [abs_lt]; constructor <;> nlinarith
    rw [hq, abs_mul, abs_of_pos ho'] at hlt
    have hq0 : q = 0 := by
      by_contra hne
      have : 1 ≤ |q| := Int.one_le_abs hne
      nlinarith
    rw [hq0, mul_zero] at hq
    linarith
  have himg : T.image (fun v : ℤ => (v + h) / (o : ℤ)) ⊆ Finset.Icc 0 ((2 * h : ℤ) / o) := by
    intro z hz
    simp only [Finset.mem_image, hT, Finset.mem_filter, Finset.mem_Icc] at hz
    obtain ⟨v, ⟨⟨hv1, hv2⟩, _⟩, rfl⟩ := hz
    rw [Finset.mem_Icc]
    constructor
    · exact Int.ediv_nonneg (by linarith) ho'.le
    · exact Int.ediv_le_ediv ho' (by linarith)
  have hc := Finset.card_le_card himg
  rw [Finset.card_image_of_injOn hinj, Int.card_Icc] at hc
  have hdiv : (((2 * h : ℤ) / o : ℤ) : ℝ) ≤ 2 * h / o := by
    have h1 := Int.ediv_mul_le (2 * h : ℤ) ho'.ne'
    have hor : (0 : ℝ) < o := by exact_mod_cast ho
    rw [le_div_iff₀ hor]
    have : ((((2 * h : ℤ) / o : ℤ) * o : ℤ) : ℝ) ≤ ((2 * h : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at this
    linarith
  have hnn : 0 ≤ (2 * h : ℤ) / o := Int.ediv_nonneg (by positivity) ho'.le
  have : (T.card : ℤ) ≤ (2 * h : ℤ) / o + 1 := by omega
  have : (T.card : ℝ) ≤ (((2 * h : ℤ) / o : ℤ) : ℝ) + 1 := by exact_mod_cast this
  linarith

end charsum

end C48

namespace C48

section charsum2

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]

lemma normSq_fchi_eq (χ : AddChar A ℂ) (h : ℕ) (x : A) :
    ((‖fchi χ h x‖ ^ 2 : ℝ) : ℂ) =
      ∑ u ∈ Finset.Icc (-(h : ℤ)) h, ∑ v ∈ Finset.Icc (-(h : ℤ)) h, (χ ^ (u - v)) x := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  unfold fchi
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [AddChar.zpow_apply, map_zpow₀, ← AddChar.inv_apply_eq_conj, inv_zpow', ← zpow_add₀ (chi_ne_zero χ x),
    sub_eq_add_neg]

lemma sum_normSq_fchi_le (χ : AddChar A ℂ) (h : ℕ) :
    ∑ x, ‖fchi χ h x‖ ^ 2 ≤ Fintype.card A * ((2 * h + 1) * (2 * h / orderOf χ + 1)) := by
  classical
  have ho : 1 ≤ orderOf χ := orderOf_pos χ
  have hC : ((∑ x, ‖fchi χ h x‖ ^ 2 : ℝ) : ℂ) =
      ∑ u ∈ Finset.Icc (-(h : ℤ)) h, ∑ v ∈ Finset.Icc (-(h : ℤ)) h,
        (if (orderOf χ : ℤ) ∣ u - v then (Fintype.card A : ℂ) else 0) := by
    rw [Complex.ofReal_sum]
    simp_rw [normSq_fchi_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [AddChar.sum_eq_ite]
    have : (χ ^ (u - v) = 0) ↔ (orderOf χ : ℤ) ∣ u - v := by
      rw [orderOf_dvd_iff_zpow_eq_one]; exact Iff.rfl
    by_cases hd : (orderOf χ : ℤ) ∣ u - v
    · rw [if_pos (this.mpr hd), if_pos hd]
    · rw [if_neg (fun h' => hd (this.mp h')), if_neg hd]
  have hR : (∑ x, ‖fchi χ h x‖ ^ 2 : ℝ) =
      ∑ u ∈ Finset.Icc (-(h : ℤ)) h, (Fintype.card A : ℝ) *
        (((Finset.Icc (-(h : ℤ)) h).filter (fun v => (orderOf χ : ℤ) ∣ u - v)).card : ℝ) := by
    apply Complex.ofReal_injective
    rw [hC]
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hR]
  calc ∑ u ∈ Finset.Icc (-(h : ℤ)) h, (Fintype.card A : ℝ) *
        (((Finset.Icc (-(h : ℤ)) h).filter (fun v => (orderOf χ : ℤ) ∣ u - v)).card : ℝ)
      ≤ ∑ _u ∈ Finset.Icc (-(h : ℤ)) h, (Fintype.card A : ℝ) * (2 * h / orderOf χ + 1) :=
        Finset.sum_le_sum fun u _ =>
          mul_le_mul_of_nonneg_left (count_residue (orderOf χ) ho h u) (by positivity)
    _ = Fintype.card A * ((2 * h + 1) * (2 * h / orderOf χ + 1)) := by
        rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
        have : (h : ℤ) + 1 - -(h : ℤ) = 2 * h + 1 := by ring
        rw [this]
        have : (((2 * h + 1 : ℤ)).toNat : ℝ) = 2 * h + 1 := by
          have : ((2 * h + 1 : ℤ)).toNat = 2 * h + 1 := by omega
          rw [this]; push_cast; ring
        rw [this]; ring

/-- first moment of `|f_χ|` for a high-order character -/
lemma sum_norm_fchi_le (χ : AddChar A ℂ) (h : ℕ) (m : ℝ)
    (hord : Real.exp (10 * m) < orderOf χ) (hh : Real.exp (10 * m) ≤ h) :
    ∑ x, ‖fchi χ h x‖ ≤ Fintype.card A * ((2 * h + 1) * (Real.sqrt 2 * Real.exp (-(5 * m)))) := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun x => ‖fchi χ h x‖)
  rw [Finset.card_univ] at hcs
  have h2 := sum_normSq_fchi_le χ h
  have hE : 0 < Real.exp (10 * m) := Real.exp_pos _
  have hordpos : (0 : ℝ) < orderOf χ := lt_trans hE hord
  have h3 : (2 * h + 1) * (2 * h / orderOf χ + 1) ≤ 2 * (2 * h + 1) ^ 2 * Real.exp (-(10 * m)) := by
    have hinv : Real.exp (-(10 * m)) = 1 / Real.exp (10 * m) := by rw [Real.exp_neg, one_div]
    have e1 : 2 * (h : ℝ) / orderOf χ ≤ 2 * h * Real.exp (-(10 * m)) := by
      rw [hinv, mul_one_div]
      exact div_le_div_of_nonneg_left (by positivity) hE hord.le
    have e2 : (1 : ℝ) ≤ (2 * h + 2) * Real.exp (-(10 * m)) := by
      rw [hinv, mul_one_div, le_div_iff₀ hE]; linarith
    have hpos : (0 : ℝ) ≤ 2 * h + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add e1 e2) hpos]
  have hcardpos : (0 : ℝ) ≤ Fintype.card A := by positivity
  have h4 : (∑ x, ‖fchi χ h x‖) ^ 2 ≤
      ((Fintype.card A : ℝ) * ((2 * h + 1) * (Real.sqrt 2 * Real.exp (-(5 * m))))) ^ 2 := by
    calc (∑ x, ‖fchi χ h x‖) ^ 2 ≤ Fintype.card A * ∑ x, ‖fchi χ h x‖ ^ 2 := by exact_mod_cast hcs
      _ ≤ Fintype.card A * (Fintype.card A * ((2 * h + 1) * (2 * h / orderOf χ + 1))) :=
          mul_le_mul_of_nonneg_left h2 hcardpos
      _ ≤ Fintype.card A * (Fintype.card A * (2 * (2 * h + 1) ^ 2 * Real.exp (-(10 * m)))) := by
          apply mul_le_mul_of_nonneg_left _ hcardpos
          exact mul_le_mul_of_nonneg_left h3 hcardpos
      _ = ((Fintype.card A : ℝ) * ((2 * h + 1) * (Real.sqrt 2 * Real.exp (-(5 * m))))) ^ 2 := by
          have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have he : Real.exp (-(5 * m)) ^ 2 = Real.exp (-(10 * m)) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          rw [mul_pow, mul_pow, mul_pow, hs, he]; ring
  exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun x _ => norm_nonneg _) (by positivity)
    two_ne_zero).mp h4

end charsum2

end C48

namespace C48

section Ebound

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]

/-- the evaluation sequence `(g_1, …, g_d, w_1, …, w_b)` -/
def ggs {d b : ℕ} (g' : Fin d → A) (w' : Fin b → A) : Fin (d + b) → A :=
  fun t => Sum.elim g' w' (finSumFinEquiv.symm t)

lemma Fchi_ggs (χ : AddChar A ℂ) (h : ℕ) {d b : ℕ} (g' : Fin d → A) (w' : Fin b → A) :
    Fchi χ h (ggs g' w') (Fin.elim0 : Fin 0 → A) =
      (∏ i, fchi χ h (g' i)) * ∏ j, fchi χ h (w' j) := by
  unfold Fchi
  rw [Fin.prod_univ_zero, mul_one, Fin.prod_univ_add]
  simp only [ggs, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
    Sum.elim_inl, Sum.elim_inr]
  rfl

instance : Finite (AddChar A ℂ) := inferInstance

lemma one_mem_charA (J : AddSubgroup A) : (1 : AddChar A ℂ) ∈ charA 1 J := by
  refine ⟨1, fun _ _ => rfl, fun g => rfl⟩

lemma charA_ncard_pos (J : AddSubgroup A) : 0 < (charA (G := A) 1 J).ncard :=
  Set.ncard_pos (Set.toFinite _) |>.mpr ⟨1, one_mem_charA J⟩

open Classical in
/-- `E_g |E(h)| ≤ (2h+1)^m 2^{d/2} e^{−5dm}`, summed form -/
lemma Eh_sum_bound (J : AddSubgroup A) {d b : ℕ} (w' : Fin b → A) (h : ℕ)
    (hh : Real.exp (10 * ((d + b : ℕ) : ℝ)) ≤ h) :
    ∑ g' : Fin d → A, ‖Eh 1 J (ggs g' w') h‖ ≤
      (Fintype.card A : ℝ) ^ d * ((2 * h + 1) ^ (d + b) *
        (Real.sqrt 2 * Real.exp (-(5 * ((d + b : ℕ) : ℝ)))) ^ d) := by
  haveI : Fintype (AddChar A ℂ) := Fintype.ofFinite _
  set m : ℝ := ((d + b : ℕ) : ℝ) with hm
  set B : Finset (AddChar A ℂ) :=
    Finset.univ.filter (fun χ => χ ∈ charA 1 J ∧ Real.exp (10 * m) < orderOf χ) with hB
  set nA : ℕ := (charA (G := A) 1 J).ncard with hnA
  have hnA0 : (0 : ℝ) < nA := by exact_mod_cast charA_ncard_pos J
  have hBle : (B.card : ℝ) ≤ nA := by
    have : B ⊆ (Set.toFinite (charA (G := A) 1 J)).toFinset := by
      intro χ hχ
      rw [Set.Finite.mem_toFinset]
      exact (Finset.mem_filter.mp hχ).2.1
    have h1 := Finset.card_le_card this
    rw [hnA, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    exact_mod_cast h1
  set Q : ℝ := Real.sqrt 2 * Real.exp (-(5 * m)) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  -- pointwise bound
  have hpt : ∀ g' : Fin d → A, ‖Eh 1 J (ggs g' w') h‖ ≤
      (1 / (nA : ℝ)) * ∑ χ ∈ B, (∏ i, ‖fchi χ h (g' i)‖) * (2 * h + 1) ^ b := by
    intro g'
    unfold Eh
    rw [norm_mul, ← hnA]
    have hn1 : ‖(1 / (nA : ℂ))‖ = 1 / (nA : ℝ) := by
      rw [norm_div, norm_one, Complex.norm_natCast]
    rw [hn1]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
    refine le_trans (norm_sum_le _ _) ?_
    have hsub : (Set.toFinite (charAplus (G := A) 1 J (ggs g' w'))).toFinset ⊆ B := by
      intro χ hχ
      rw [Set.Finite.mem_toFinset] at hχ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ.1, by simpa [hm] using hχ.2.2⟩
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _) ?_
    refine Finset.sum_le_sum fun χ _ => ?_
    rw [Fchi_ggs, norm_mul, norm_prod, norm_prod]
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    calc ∏ j, ‖fchi χ h (w' j)‖ ≤ ∏ _j : Fin b, ((2 * h + 1 : ℝ)) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => norm_fchi_le χ h (w' j))
      _ = (2 * h + 1) ^ b := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc ∑ g' : Fin d → A, ‖Eh 1 J (ggs g' w') h‖
      ≤ ∑ g' : Fin d → A, (1 / (nA : ℝ)) * ∑ χ ∈ B, (∏ i, ‖fchi χ h (g' i)‖) * (2 * h + 1) ^ b :=
        Finset.sum_le_sum fun g' _ => hpt g'
    _ = (1 / (nA : ℝ)) * ∑ χ ∈ B, (∏ i : Fin d, ∑ x, ‖fchi χ h x‖) * (2 * h + 1) ^ b := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [← Finset.sum_mul, Fintype.prod_sum]
    _ ≤ (1 / (nA : ℝ)) * ∑ _χ ∈ B, ((Fintype.card A : ℝ) * ((2 * h + 1) * Q)) ^ d * (2 * h + 1) ^ b := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine Finset.sum_le_sum fun χ hχ => ?_
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        apply pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        have hχ' := (Finset.mem_filter.mp hχ).2.2
        have hhm : Real.exp (10 * m) ≤ h := hh
        exact sum_norm_fchi_le χ h m hχ' hhm
    _ ≤ (Fintype.card A : ℝ) ^ d * ((2 * h + 1) ^ (d + b) * Q ^ d) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hX : 0 ≤ ((Fintype.card A : ℝ) * ((2 * h + 1) * Q)) ^ d * (2 * h + 1) ^ b := by
          positivity
        calc 1 / (nA : ℝ) * (B.card * (((Fintype.card A : ℝ) * ((2 * h + 1) * Q)) ^ d * (2 * h + 1) ^ b))
            ≤ 1 / (nA : ℝ) * (nA * (((Fintype.card A : ℝ) * ((2 * h + 1) * Q)) ^ d * (2 * h + 1) ^ b)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBle hX) (by positivity)
          _ = (Fintype.card A : ℝ) ^ d * ((2 * h + 1) ^ (d + b) * Q ^ d) := by
              rw [mul_pow, mul_pow, pow_add]
              field_simp

end Ebound

end C48

namespace C48

section transfer

variable {G : Type*} [AddCommGroup G] (S K : AddSubgroup G) [Fintype S]

open Classical in
/-- the counting transfer between `Λ ⊆ ℤ^{d ⊕ b}` (in `G`) and `L_1 ⊆ ℤ^{d+b}` (in `S`) -/
lemma count_transfer {d b : ℕ} (g' : Fin d → S) (w' : Fin b → S) (h : ℕ) :
    ((box (Fin d ⊕ Fin b) h).filter
        (fun z => z ∈ preLattice K (Sum.elim (fun i => (g' i : G)) (fun j => (w' j : G))))).card =
      ((box (Fin (d + b)) h).filter
        (fun z => z ∈ LMd 1 (K.addSubgroupOf S) (ggs g' w'))).card := by
  classical
  apply Finset.card_nbij' (fun z => z ∘ finSumFinEquiv.symm) (fun z => z ∘ finSumFinEquiv)
  · intro z hz
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hz ⊢
    obtain ⟨hzb, hzL⟩ := hz
    refine ⟨?_, ?_⟩
    · rw [mem_box_iff] at hzb ⊢
      intro t; exact hzb _
    · unfold LMd preLattice at *
      rw [AddSubgroup.mem_comap] at hzL ⊢
      rw [AddSubgroup.mem_addSubgroupOf]
      unfold evalHom at hzL ⊢
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul] at hzL ⊢
      rw [AddSubgroup.val_finset_sum]
      have : ∑ t : Fin (d + b), (((z ∘ finSumFinEquiv.symm) t • ggs g' w' t : S) : G) =
          ∑ i : Fin d ⊕ Fin b, z i • Sum.elim (fun i => (g' i : G)) (fun j => (w' j : G)) i := by
        rw [← Equiv.sum_comp finSumFinEquiv]
        refine Fintype.sum_congr _ _ fun i => ?_
        simp only [Function.comp_apply, Equiv.symm_apply_apply, ggs, AddSubgroup.coe_zsmul]
        rcases i with i | i <;> rfl
      rw [this]; exact hzL
  · intro z hz
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hz ⊢
    obtain ⟨hzb, hzL⟩ := hz
    refine ⟨?_, ?_⟩
    · rw [mem_box_iff] at hzb ⊢
      intro t; exact hzb _
    · unfold LMd preLattice at *
      rw [AddSubgroup.mem_comap] at hzL ⊢
      rw [AddSubgroup.mem_addSubgroupOf] at hzL
      unfold evalHom at hzL ⊢
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul] at hzL ⊢
      rw [AddSubgroup.val_finset_sum] at hzL
      have : ∑ t : Fin (d + b), ((z t • ggs g' w' t : S) : G) =
          ∑ i : Fin d ⊕ Fin b, (z ∘ finSumFinEquiv) i • Sum.elim (fun i => (g' i : G)) (fun j => (w' j : G)) i := by
        rw [← Equiv.sum_comp finSumFinEquiv]
        refine Fintype.sum_congr _ _ fun i => ?_
        simp only [Function.comp_apply, ggs, Equiv.symm_apply_apply, AddSubgroup.coe_zsmul]
        rcases i with i | i <;> rfl
      rw [← this]; exact hzL
  · intro z _; funext i; simp
  · intro z _; funext t; simp

/-- `V(h) = c_V (2h+1)^m` with `c_V ≥ 1/|S|` -/
lemma Vh_eq {d : ℕ} (gg : Fin d → S) (h : ℕ) :
    Vh 1 (K.addSubgroupOf S) gg h =
      ((Nat.card (Kprime 1 (K.addSubgroupOf S)) : ℝ) /
        (Nat.card (SM 1 gg ⊔ Kprime 1 (K.addSubgroupOf S) : AddSubgroup S))) * (2 * h + 1) ^ d := by
  unfold Vh; ring

lemma cV_ge {d : ℕ} (gg : Fin d → S) :
    1 / (Fintype.card S : ℝ) ≤ ((Nat.card (Kprime 1 (K.addSubgroupOf S)) : ℝ) /
        (Nat.card (SM 1 gg ⊔ Kprime 1 (K.addSubgroupOf S) : AddSubgroup S))) := by
  have h1 : (1 : ℝ) ≤ Nat.card (Kprime 1 (K.addSubgroupOf S)) := by
    exact_mod_cast Nat.card_pos
  have h2 : (Nat.card (SM 1 gg ⊔ Kprime 1 (K.addSubgroupOf S) : AddSubgroup S) : ℝ) ≤ Fintype.card S := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast Finite.card_subtype_le _
  have h3 : (0 : ℝ) < Nat.card (SM 1 gg ⊔ Kprime 1 (K.addSubgroupOf S) : AddSubgroup S) := by
    exact_mod_cast Nat.card_pos
  rw [div_le_div_iff₀ (by positivity) h3]
  nlinarith

end transfer

end C48

namespace C48

section compare

lemma one_add_pow_le_two (m : ℕ) (x : ℝ) (hx : 0 ≤ x) (hmx : (m : ℝ) * x ≤ 1 / 2) :
    (1 + x) ^ m ≤ 2 := by
  have h1 : (1 + x) ^ m ≤ Real.exp x ^ m := by
    apply pow_le_pow_left₀ (by linarith)
    have := Real.add_one_le_exp x; linarith
  rw [← Real.exp_nat_mul] at h1
  have h2 : Real.exp (m * x) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hmx
  have h3 : Real.exp (1 / 2) ≤ 2 := by
    have := Real.exp_one_lt_d9
    have h4 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  linarith

/-- the deterministic two-scale comparison -/
lemma det_compare (m : ℕ) (hm : 10 ≤ m) (c h0 : ℝ) (hc : 0 < c) (hh0 : (m : ℝ) ≤ h0)
    (k : ℝ) (hk : k = 8 * m * 2 ^ m) (N0 N1 : ℝ)
    (hb0 : |N0 - c * (2 * h0 + 1) ^ m| ≤ 1.145 / m * (c * (2 * h0 + 1) ^ m))
    (hb1 : |N1 - c * (2 * (k * h0) + 1) ^ m| ≤ 1.145 / m * (c * (2 * (k * h0) + 1) ^ m)) :
    (2 * m - 1) * (2 * k) ^ (m - 1) * N0 < N1 := by
  have hmr : (10 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hh00 : 0 < h0 := by linarith
  have hk1 : 1 ≤ k := by rw [hk]; have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num); nlinarith
  have hfrac : 1.145 / (m : ℝ) ≤ 0.1145 := by rw [div_le_iff₀ hm0]; linarith
  have hfrac0 : 0 ≤ 1.145 / (m : ℝ) := by positivity
  -- upper bound for N0, lower bound for N1
  set V0 := c * (2 * h0 + 1) ^ m with hV0
  set V1 := c * (2 * (k * h0) + 1) ^ m with hV1
  have hV0p : 0 < V0 := by positivity
  have hV1p : 0 < V1 := by positivity
  have hN0 : N0 ≤ 1.1145 * V0 := by
    have := (abs_le.mp hb0).2
    nlinarith
  have hN1 : 0.8855 * V1 ≤ N1 := by
    have := (abs_le.mp hb1).1
    nlinarith
  -- (2h0+1)^m ≤ 2 (2h0)^m
  have hpow0 : (2 * h0 + 1) ^ m ≤ 2 * (2 * h0) ^ m := by
    have e : 2 * h0 + 1 = (2 * h0) * (1 + 1 / (2 * h0)) := by field_simp
    rw [e, mul_pow]
    have : (1 + 1 / (2 * h0)) ^ m ≤ 2 := by
      apply one_add_pow_le_two m _ (by positivity)
      rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    have hp : 0 ≤ (2 * h0) ^ m := by positivity
    nlinarith
  have hpow1 : (2 * (k * h0)) ^ m ≤ (2 * (k * h0) + 1) ^ m :=
    pow_le_pow_left₀ (by positivity) (by linarith) m
  -- write everything via X = c (2h0)^m k^{m-1}
  have hm1 : m = (m - 1) + 1 := by omega
  set X := c * (2 * h0) ^ m * k ^ (m - 1) with hX
  have hXp : 0 < X := by positivity
  have hL : (2 * m - 1) * (2 * k) ^ (m - 1) * N0 ≤ (2 * m - 1) * 2 ^ (m - 1) * (1.1145 * 2) * X := by
    have h2m : (0 : ℝ) ≤ 2 * m - 1 := by linarith
    have hkp : (0 : ℝ) ≤ (2 * k) ^ (m - 1) := by positivity
    calc (2 * m - 1) * (2 * k) ^ (m - 1) * N0 ≤ (2 * m - 1) * (2 * k) ^ (m - 1) * (1.1145 * V0) :=
          mul_le_mul_of_nonneg_left hN0 (mul_nonneg h2m hkp)
      _ ≤ (2 * m - 1) * (2 * k) ^ (m - 1) * (1.1145 * (c * (2 * (2 * h0) ^ m))) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg h2m hkp)
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hpow0 hc.le
      _ = (2 * m - 1) * 2 ^ (m - 1) * (1.1145 * 2) * X := by
          rw [hX, mul_pow]; ring
  have hR : 0.8855 * k * X ≤ N1 := by
    have : 0.8855 * k * X ≤ 0.8855 * V1 := by
      rw [hX, hV1]
      have e : k * (c * (2 * h0) ^ m * k ^ (m - 1)) = c * (2 * (k * h0)) ^ m := by
        have e1 : (k * (2 * h0)) ^ m = k ^ m * (2 * h0) ^ m := mul_pow k (2 * h0) m
        have e2 : k ^ m = k * k ^ (m - 1) := (mul_pow_sub_one (by omega : m ≠ 0) k).symm
        rw [show 2 * (k * h0) = k * (2 * h0) by ring, e1, e2]
        ring
      have : 0.8855 * k * (c * (2 * h0) ^ m * k ^ (m - 1)) = 0.8855 * (c * (2 * (k * h0)) ^ m) := by
        rw [mul_assoc, e]
      rw [this]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul_of_nonneg_left hpow1 hc.le
    linarith
  -- the numerical comparison
  have hnum : (2 * m - 1) * 2 ^ (m - 1) * (1.1145 * 2) < 0.8855 * k := by
    rw [hk]
    have h2 : (2 : ℝ) ^ m = 2 * 2 ^ (m - 1) := (mul_pow_sub_one (by omega : m ≠ 0) 2).symm
    rw [h2]
    have hp : (0 : ℝ) < 2 ^ (m - 1) := by positivity
    nlinarith
  calc (2 * m - 1) * (2 * k) ^ (m - 1) * N0 ≤ (2 * m - 1) * 2 ^ (m - 1) * (1.1145 * 2) * X := hL
    _ < 0.8855 * k * X := by
        exact mul_lt_mul_of_pos_right hnum hXp
    _ ≤ N1 := hR

end compare

end C48

namespace C48

section numerics

lemma pow_two_eq_exp (N : ℕ) : (2 : ℝ) ^ N = Real.exp (N * Real.log 2) := by
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-- the Markov numerics: `m |S| 2^{d/2} e^{−5dm} ≤ e^{−2m²}` -/
lemma markov_num (d b : ℕ) (hb : b ≤ d) (hm : 10 ≤ d + b) (cardS : ℝ) (hc : cardS ≤ (2 : ℝ) ^ (d ^ 2)) :
    ((d + b : ℕ) : ℝ) * cardS * (Real.sqrt 2 * Real.exp (-(5 * ((d + b : ℕ) : ℝ)))) ^ d ≤
      Real.exp (-2 * ((d + b : ℕ) : ℝ) ^ 2) := by
  set m : ℝ := ((d + b : ℕ) : ℝ) with hmdef
  have hmr : (10 : ℝ) ≤ m := by rw [hmdef]; exact_mod_cast hm
  have hb0 : (0 : ℝ) ≤ b := by positivity
  have hbd : (b : ℝ) ≤ d := by exact_mod_cast hb
  have hmsum : m = (d : ℝ) + b := by rw [hmdef]; push_cast; ring
  have hdm : (d : ℝ) ≤ m := by rw [hmsum]; linarith
  have hdm2 : m ≤ 2 * d := by rw [hmsum]; linarith
  have hl2 := Real.log_two_lt_d9
  have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : m ≤ Real.exp m := by have := Real.add_one_le_exp m; linarith
  have h2 : (2 : ℝ) ^ (d ^ 2) ≤ Real.exp (0.7 * (d : ℝ) ^ 2) := by
    rw [pow_two_eq_exp]
    apply Real.exp_le_exp.mpr
    push_cast
    have : (0 : ℝ) ≤ (d : ℝ) ^ 2 := by positivity
    nlinarith
  have h3 : Real.sqrt 2 ^ d ≤ Real.exp (0.35 * d) := by
    have : Real.sqrt 2 = Real.exp (Real.log 2 / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
    rw [this, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have : (0 : ℝ) ≤ d := by positivity
    nlinarith
  have hc0 : 0 ≤ cardS ∨ cardS < 0 := le_or_gt 0 cardS
  rcases hc0 with hc0 | hc0
  · rw [mul_pow, ← Real.exp_nat_mul]
    calc m * cardS * (Real.sqrt 2 ^ d * Real.exp (d * -(5 * m)))
        ≤ Real.exp m * Real.exp (0.7 * (d : ℝ) ^ 2) * (Real.exp (0.35 * d) * Real.exp (d * -(5 * m))) := by
          apply mul_le_mul (mul_le_mul h1 (le_trans hc h2) hc0 (Real.exp_pos _).le)
            (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le) (by positivity) (by positivity)
      _ = Real.exp (m + 0.7 * (d : ℝ) ^ 2 + 0.35 * d + d * -(5 * m)) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
      _ ≤ Real.exp (-2 * m ^ 2) := by
          apply Real.exp_le_exp.mpr
          nlinarith
  · have : m * cardS * (Real.sqrt 2 * Real.exp (-(5 * m))) ^ d ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg
      · nlinarith
      · positivity
    linarith [Real.exp_pos (-2 * m ^ 2)]

lemma poly_lt_exp (m : ℕ) (hm : 10 ≤ m) : 16 * (m : ℝ) ^ 4 < (3.69 : ℝ) ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk' : (10 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : ((k + 1 : ℕ) : ℝ) ^ 4 ≤ 1.4641 * (k : ℝ) ^ 4 := by
      push_cast
      have : (k : ℝ) + 1 ≤ 1.1 * k := by linarith
      have h2 : ((k : ℝ) + 1) ^ 4 ≤ (1.1 * k) ^ 4 := pow_le_pow_left₀ (by positivity) this 4
      calc ((k : ℝ) + 1) ^ 4 ≤ (1.1 * k) ^ 4 := h2
        _ = 1.4641 * (k : ℝ) ^ 4 := by ring
    rw [pow_succ (3.69 : ℝ) k]
    have hz : (0 : ℝ) < 3.69 ^ k := by positivity
    nlinarith

/-- the final norm numerics: `m √m h₁ < e^{33m}` -/
lemma final_num (m : ℕ) (hm : 10 ≤ m) :
    (m : ℝ) * ((8 * m * 2 ^ m) * (m * ⌈Real.exp (31 * m)⌉₊ : ℕ) : ℝ) * Real.sqrt m <
      Real.exp (33 * m) := by
  have hmr : (10 : ℝ) ≤ m := by exact_mod_cast hm
  have hE := Real.exp_pos (31 * (m : ℝ))
  have hceil : ((⌈Real.exp (31 * m)⌉₊ : ℕ) : ℝ) ≤ 2 * Real.exp (31 * m) := by
    have := Nat.ceil_lt_add_one hE.le
    have h1 : (1 : ℝ) ≤ Real.exp (31 * m) := Real.one_le_exp (by positivity)
    linarith
  have hsq : Real.sqrt m ≤ m := by
    have h0 : (0 : ℝ) ≤ m := by positivity
    calc Real.sqrt m ≤ Real.sqrt ((m : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = m := Real.sqrt_sq h0
  have hpoly := poly_lt_exp m hm
  have he2 : (7.38 : ℝ) ≤ Real.exp 2 := by
    have := Real.exp_one_gt_d9
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]; nlinarith
  have hexp : (2 : ℝ) ^ m * (3.69 : ℝ) ^ m ≤ Real.exp (2 * m) := by
    rw [← mul_pow, show Real.exp (2 * m) = Real.exp 2 ^ m by rw [← Real.exp_nat_mul]; ring_nf]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) m
  have h33 : Real.exp (33 * m) = Real.exp (2 * m) * Real.exp (31 * m) := by
    rw [← Real.exp_add]; ring_nf
  rw [h33]
  push_cast
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  calc (m : ℝ) * (8 * m * 2 ^ m * (m * (⌈Real.exp (31 * m)⌉₊ : ℝ))) * Real.sqrt m
      ≤ (m : ℝ) * (8 * m * 2 ^ m * (m * (2 * Real.exp (31 * m)))) * m := by
        apply mul_le_mul _ hsq (Real.sqrt_nonneg _) (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hceil (by positivity)
    _ = (16 * (m : ℝ) ^ 4) * 2 ^ m * Real.exp (31 * m) := by ring
    _ < (3.69 : ℝ) ^ m * 2 ^ m * Real.exp (31 * m) := by
        apply mul_lt_mul_of_pos_right _ hE
        exact mul_lt_mul_of_pos_right hpoly h2m
    _ ≤ Real.exp (2 * m) * Real.exp (31 * m) := by
        apply mul_le_mul_of_nonneg_right _ hE.le
        linarith

end numerics

end C48

namespace C48

section main

lemma markov {α : Type*} [Fintype α] (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (t : ℝ) :
    ((Finset.univ.filter (fun a => t < f a)).card : ℝ) * t ≤ ∑ a, f a := by
  classical
  calc ((Finset.univ.filter (fun a => t < f a)).card : ℝ) * t
      = ∑ _a ∈ Finset.univ.filter (fun a => t < f a), t := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ Finset.univ.filter (fun a => t < f a), f a :=
        Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp ha).2.le
    _ ≤ ∑ a, f a := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun a _ _ => hf a)

open Classical in
/-- the per-scale estimate `|N − V| ≤ (1.145/m) V` on the good event -/
lemma scale_bound {G : Type*} [AddCommGroup G] (S K : AddSubgroup G) [Fintype S]
    (d b : ℕ) (hm : 10 ≤ d + b) (g' : Fin d → S) (w' : Fin b → S) (h : ℕ)
    (hh : ((d + b : ℕ) : ℝ) * Real.exp (31 * ((d + b : ℕ) : ℝ)) ≤ h)
    (hg : ‖Eh 1 (K.addSubgroupOf S) (ggs g' w') h‖ ≤
      (2 * h + 1) ^ (d + b) / (((d + b : ℕ) : ℝ) * Fintype.card S)) :
    |(((box (Fin d ⊕ Fin b) h).filter
        (fun z => z ∈ preLattice K (Sum.elim (fun i => (g' i : G)) (fun j => (w' j : G))))).card : ℝ) -
      ((Nat.card (Kprime 1 (K.addSubgroupOf S)) : ℝ) /
        (Nat.card (SM 1 (ggs g' w') ⊔ Kprime 1 (K.addSubgroupOf S) : AddSubgroup S))) *
          (2 * h + 1) ^ (d + b)| ≤
      1.145 / ((d + b : ℕ) : ℝ) * (((Nat.card (Kprime 1 (K.addSubgroupOf S)) : ℝ) /
        (Nat.card (SM 1 (ggs g' w') ⊔ Kprime 1 (K.addSubgroupOf S) : AddSubgroup S))) *
          (2 * h + 1) ^ (d + b)) := by
  classical
  set m : ℝ := ((d + b : ℕ) : ℝ) with hmdef
  have hmr : (10 : ℝ) ≤ m := by rw [hmdef]; exact_mod_cast hm
  have hE := Real.exp_pos (31 * m)
  have hh1 : 1 ≤ h := by
    have : (1 : ℝ) ≤ h := by
      have h1 : (1 : ℝ) ≤ Real.exp (31 * m) := Real.one_le_exp (by positivity)
      nlinarith
    exact_mod_cast this
  have hhpos : (0 : ℝ) < h := by exact_mod_cast hh1
  obtain ⟨hcount, -, heps⟩ := lemma_4_14 S (K.addSubgroupOf S) (d + b) 1 h (by omega) le_rfl hh1 (ggs g' w')
  have heps' := heps (by omega) (by
    have : Real.exp (31 * m) ≤ m * Real.exp (31 * m) := by nlinarith
    rw [hmdef] at this hh; push_cast at this hh ⊢; linarith)
  rw [← count_transfer S K g' w' h] at hcount
  set cV := ((Nat.card (Kprime 1 (K.addSubgroupOf S)) : ℝ) /
    (Nat.card (SM 1 (ggs g' w') ⊔ Kprime 1 (K.addSubgroupOf S) : AddSubgroup S))) with hcV
  have hcV1 := cV_ge S K (ggs g' w')
  rw [← hcV] at hcV1
  have hcard : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hcV0 : 0 < cV := lt_of_lt_of_le (by positivity) hcV1
  set V := cV * (2 * h + 1) ^ (d + b) with hV
  have hVeq : Vh 1 (K.addSubgroupOf S) (ggs g' w') h = V := by rw [Vh_eq]
  rw [hVeq] at hcount
  set N := (((box (Fin d ⊕ Fin b) h).filter
        (fun z => z ∈ preLattice K (Sum.elim (fun i => (g' i : G)) (fun j => (w' j : G))))).card : ℝ)
    with hN
  have hNc : ((N : ℝ) : ℂ) = (V : ℂ) * (1 + epsh 1 (K.addSubgroupOf S) (ggs g' w') h) +
      Eh 1 (K.addSubgroupOf S) (ggs g' w') h := by
    rw [hN]; push_cast; exact hcount
  have hdiff : ((N - V : ℝ) : ℂ) = (V : ℂ) * epsh 1 (K.addSubgroupOf S) (ggs g' w') h +
      Eh 1 (K.addSubgroupOf S) (ggs g' w') h := by
    push_cast; rw [hNc]; ring
  have hV0 : 0 ≤ V := by positivity
  have habs : |N - V| ≤ V * ‖epsh 1 (K.addSubgroupOf S) (ggs g' w') h‖ +
      ‖Eh 1 (K.addSubgroupOf S) (ggs g' w') h‖ := by
    have : ‖((N - V : ℝ) : ℂ)‖ = |N - V| := Complex.norm_real _
    rw [← this, hdiff]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hV0]
  rw [← hmdef] at heps'
  have h1 : V * ‖epsh 1 (K.addSubgroupOf S) (ggs g' w') h‖ ≤ V * (0.145 / m) := by
    apply mul_le_mul_of_nonneg_left _ hV0
    refine le_trans heps' ?_
    rw [div_le_div_iff₀ hhpos (by positivity)]
    have := mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 0.145)
    nlinarith
  have h2 : ‖Eh 1 (K.addSubgroupOf S) (ggs g' w') h‖ ≤ V / m := by
    refine le_trans hg ?_
    rw [hV, div_le_div_iff₀ (by positivity) (by positivity)]
    have hp : (0 : ℝ) ≤ (2 * h + 1) ^ (d + b) := by positivity
    have : (2 * (h : ℝ) + 1) ^ (d + b) * m ≤ cV * (2 * h + 1) ^ (d + b) * (m * Fintype.card S) := by
      have h3 : 1 ≤ cV * Fintype.card S := by
        have h4 := hcV1
        rw [div_le_iff₀ hcard] at h4; linarith
      have hpm : (0 : ℝ) ≤ (2 * h + 1) ^ (d + b) * m := by positivity
      nlinarith
    linarith
  calc |N - V| ≤ V * (0.145 / m) + V / m := by linarith
    _ = 1.145 / m * V := by ring

end main

end C48

namespace C48

section main2

open Classical in
/-- on the good event at both scales the lattice has a short basis -/
lemma good_imp_short {G : Type*} [AddCommGroup G] (S K : AddSubgroup G) [Fintype S]
    (d b : ℕ) (hm : 10 ≤ d + b) (g' : Fin d → S) (w' : Fin b → S)
    (hg0 : ‖Eh 1 (K.addSubgroupOf S) (ggs g' w') ((d + b) * ⌈Real.exp (31 * ((d + b : ℕ) : ℝ))⌉₊)‖ ≤
      (2 * (((d + b) * ⌈Real.exp (31 * ((d + b : ℕ) : ℝ))⌉₊ : ℕ) : ℝ) + 1) ^ (d + b) /
        (((d + b : ℕ) : ℝ) * Fintype.card S))
    (hg1 : ‖Eh 1 (K.addSubgroupOf S) (ggs g' w')
        ((8 * (d + b) * 2 ^ (d + b)) * ((d + b) * ⌈Real.exp (31 * ((d + b : ℕ) : ℝ))⌉₊))‖ ≤
      (2 * (((8 * (d + b) * 2 ^ (d + b)) * ((d + b) * ⌈Real.exp (31 * ((d + b : ℕ) : ℝ))⌉₊) : ℕ) : ℝ)
        + 1) ^ (d + b) / (((d + b : ℕ) : ℝ) * Fintype.card S)) :
    HasShortBasis (preLattice K (Sum.elim (fun i => (g' i : G)) (fun j => (w' j : G))))
      (Real.exp (33 * ((d + b : ℕ) : ℝ))) := by
  haveI : NeZero (d + b) := ⟨by omega⟩
  set m := d + b with hmdef
  set h0 : ℕ := m * ⌈Real.exp (31 * (m : ℝ))⌉₊ with hh0def
  set k : ℕ := 8 * m * 2 ^ m with hkdef
  have hmr : (10 : ℝ) ≤ m := by exact_mod_cast hm
  have hE := Real.exp_pos (31 * (m : ℝ))
  have hceil : Real.exp (31 * (m : ℝ)) ≤ (⌈Real.exp (31 * (m : ℝ))⌉₊ : ℝ) := Nat.le_ceil _
  have hh0r : (m : ℝ) * Real.exp (31 * (m : ℝ)) ≤ (h0 : ℝ) := by
    rw [hh0def]; push_cast
    exact mul_le_mul_of_nonneg_left hceil (by positivity)
  have hk1 : 1 ≤ k := by rw [hkdef]; have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; nlinarith
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hh1r : (m : ℝ) * Real.exp (31 * (m : ℝ)) ≤ ((k * h0 : ℕ) : ℝ) := by
    push_cast
    have : (0 : ℝ) ≤ h0 := by positivity
    nlinarith
  have hh0m : (m : ℝ) ≤ h0 := by
    have : (1 : ℝ) ≤ Real.exp (31 * (m : ℝ)) := Real.one_le_exp (by positivity)
    nlinarith
  have hh01 : 1 ≤ h0 := by
    have : (1 : ℝ) ≤ h0 := by linarith
    exact_mod_cast this
  have sb0 := scale_bound S K d b hm g' w' h0 hh0r hg0
  have sb1 := scale_bound S K d b hm g' w' (k * h0) hh1r hg1
  set Λ := preLattice K (Sum.elim (fun i => (g' i : G)) (fun j => (w' j : G))) with hΛ
  set cV := ((Nat.card (Kprime 1 (K.addSubgroupOf S)) : ℝ) /
    (Nat.card (SM 1 (ggs g' w') ⊔ Kprime 1 (K.addSubgroupOf S) : AddSubgroup S))) with hcV
  have hcV1 := cV_ge S K (ggs g' w')
  rw [← hcV] at hcV1
  have hcard : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hcV0 : 0 < cV := lt_of_lt_of_le (by positivity) hcV1
  set N0 := ((box (Fin d ⊕ Fin b) h0).filter (fun z => z ∈ Λ)).card with hN0
  set N1 := ((box (Fin d ⊕ Fin b) (k * h0)).filter (fun z => z ∈ Λ)).card with hN1
  have sb1' : |(N1 : ℝ) - cV * (2 * ((k : ℝ) * h0) + 1) ^ m| ≤
      1.145 / (m : ℝ) * (cV * (2 * ((k : ℝ) * h0) + 1) ^ m) := by
    have := sb1; rw [Nat.cast_mul] at this; exact this
  have hcmp := det_compare m hm cV (h0 : ℝ) hcV0 hh0m (k : ℝ) (by rw [hkdef]; push_cast; ring)
    (N0 : ℝ) (N1 : ℝ) sb0 sb1'
  have hcountN : (2 * m - 1) * (2 * k) ^ (m - 1) * N0 < N1 := by
    have h2m : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have : (((2 * m - 1) * (2 * k) ^ (m - 1) * N0 : ℕ) : ℝ) < (N1 : ℝ) := by
      push_cast [Nat.cast_sub (show 1 ≤ 2 * m by omega)]
      exact hcmp
    exact_mod_cast this
  obtain ⟨v, hvΛ, hvbox, hli⟩ := indep_of_count finSumFinEquiv Λ h0 k hh01 hk1 hcountN
  have hvh : ∀ j t, |((v j t : ℤ) : ℝ)| ≤ ((k * h0 : ℕ) : ℝ) := by
    intro j t
    have := (mem_box_iff _ _).mp (hvbox j) t
    rw [abs_le]
    constructor
    · have h1 := this.1; push_cast at h1 ⊢; exact_mod_cast h1
    · have h1 := this.2; push_cast at h1 ⊢; exact_mod_cast h1
  obtain ⟨bb, hbasis, hnorm⟩ := short_basis_of_indep finSumFinEquiv v hli Λ hvΛ
    ((k * h0 : ℕ) : ℝ) (by positivity) hvh
  refine ⟨bb, hbasis, fun j => lt_of_le_of_lt (hnorm j) ?_⟩
  have hfin := final_num (d + b) hm
  simp only [hkdef, hh0def, hmdef] at hfin ⊢
  exact_mod_cast hfin

end main2

end C48


open C48 in
/-- arXiv:2609.36480v2, Corollary 4.8 (uniform sampling from `S`, short basis w.p. `≥ 1 − 2e^{−2m²}`). -/
theorem solution (G : Type*) [AddCommGroup G] [Finite G] (n : ℕ) (hG : Nat.card G ≤ 2 ^ n)
    (K S : AddSubgroup G) (d b : ℕ) (hd : ⌈Real.sqrt n⌉₊ ≤ d) (hb : b ≤ d) (hm : 10 ≤ d + b)
    (w : Fin b → G) (hw : ∀ l, w l ∈ S) :
    1 - 2 * Real.exp (-2 * ((d + b : ℕ) : ℝ) ^ 2) ≤
      probUnifSub S d (fun g => HasShortBasis (preLattice K (Sum.elim g w))
        (Real.exp (33 * ((d + b : ℕ) : ℝ)))) := by
  classical
  letI : Fintype S := Fintype.ofFinite S
  set T := Real.exp (33 * ((d + b : ℕ) : ℝ)) with hT
  set w' : Fin b → S := fun j => ⟨w j, hw j⟩ with hw'
  set h0 : ℕ := (d + b) * ⌈Real.exp (31 * ((d + b : ℕ) : ℝ))⌉₊ with hh0
  set h1 : ℕ := (8 * (d + b) * 2 ^ (d + b)) * ((d + b) * ⌈Real.exp (31 * ((d + b : ℕ) : ℝ))⌉₊) with hh1
  set thr : ℕ → ℝ := fun h => (2 * (h : ℝ) + 1) ^ (d + b) / (((d + b : ℕ) : ℝ) * Fintype.card S)
    with hthr
  set E : ℕ → (Fin d → S) → ℝ := fun h g' => ‖Eh 1 (K.addSubgroupOf S) (ggs g' w') h‖ with hE
  set bad : ℕ → Finset (Fin d → S) := fun h => Finset.univ.filter (fun g' => thr h < E h g')
    with hbad
  set mr : ℝ := ((d + b : ℕ) : ℝ) with hmr
  have hmr10 : (10 : ℝ) ≤ mr := by rw [hmr]; exact_mod_cast hm
  have hcardpos : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  -- `|S| ≤ 2^{d²}`
  have hcardS : (Fintype.card S : ℝ) ≤ (2 : ℝ) ^ (d ^ 2) := by
    have h1' : Fintype.card S ≤ Nat.card G := by
      rw [← Nat.card_eq_fintype_card]; exact Finite.card_subtype_le _
    have h2' : n ≤ d ^ 2 := by
      have hs : Real.sqrt n ≤ d := le_trans (Nat.le_ceil _) (by exact_mod_cast hd)
      have : (n : ℝ) ≤ (d : ℝ) ^ 2 := by
        have h0' : (0 : ℝ) ≤ Real.sqrt n := Real.sqrt_nonneg _
        calc (n : ℝ) = Real.sqrt n ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ h0' hs 2
      exact_mod_cast this
    have h3' : (Fintype.card S : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast le_trans h1' hG
    exact le_trans h3' (pow_le_pow_right₀ (by norm_num) h2')
  -- Markov at a scale
  have hbadb : ∀ h : ℕ, mr * Real.exp (31 * mr) ≤ h →
      ((bad h).card : ℝ) ≤ Real.exp (-2 * mr ^ 2) * (Fintype.card S : ℝ) ^ d := by
    intro h hh
    have hE10 : Real.exp (10 * ((d + b : ℕ) : ℝ)) ≤ h := by
      have h1' : Real.exp (10 * mr) ≤ Real.exp (31 * mr) := Real.exp_le_exp.mpr (by linarith)
      have h2' : Real.exp (31 * mr) ≤ mr * Real.exp (31 * mr) := by
        have := Real.exp_pos (31 * mr); nlinarith
      linarith
    have hmk := markov (E h) (fun _ => norm_nonneg _) (thr h)
    have hsum := Eh_sum_bound (K.addSubgroupOf S) w' h hE10
    have hthr0 : 0 < thr h := by simp only [hthr]; positivity
    have hnum := markov_num d b hb hm (Fintype.card S) hcardS
    set Q := Real.sqrt 2 * Real.exp (-(5 * ((d + b : ℕ) : ℝ))) with hQ
    have hkey : (Fintype.card S : ℝ) ^ d * ((2 * h + 1) ^ (d + b) * Q ^ d) =
        (Fintype.card S : ℝ) ^ d * (mr * Fintype.card S * Q ^ d) * thr h := by
      simp only [hthr, hmr]
      field_simp
    have : ((bad h).card : ℝ) * thr h ≤ (Real.exp (-2 * mr ^ 2) * (Fintype.card S : ℝ) ^ d) * thr h := by
      calc ((bad h).card : ℝ) * thr h ≤ ∑ g', E h g' := hmk
        _ ≤ (Fintype.card S : ℝ) ^ d * ((2 * h + 1) ^ (d + b) * Q ^ d) := hsum
        _ = (Fintype.card S : ℝ) ^ d * (mr * Fintype.card S * Q ^ d) * thr h := hkey
        _ ≤ (Real.exp (-2 * mr ^ 2) * (Fintype.card S : ℝ) ^ d) * thr h := by
            apply mul_le_mul_of_nonneg_right _ hthr0.le
            rw [mul_comm (Real.exp _)]
            exact mul_le_mul_of_nonneg_left hnum (by positivity)
    exact le_of_mul_le_mul_right this hthr0
  have hh0r : mr * Real.exp (31 * mr) ≤ (h0 : ℝ) := by
    simp only [hh0, hmr]; push_cast
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
  have hh1r : mr * Real.exp (31 * mr) ≤ (h1 : ℝ) := by
    have hk : (1 : ℝ) ≤ ((8 * (d + b) * 2 ^ (d + b) : ℕ) : ℝ) := by
      have : 1 ≤ 8 * (d + b) * 2 ^ (d + b) := by
        have : 1 ≤ 2 ^ (d + b) := Nat.one_le_two_pow
        nlinarith
      exact_mod_cast this
    have : (h1 : ℝ) = ((8 * (d + b) * 2 ^ (d + b) : ℕ) : ℝ) * (h0 : ℝ) := by
      simp only [hh1, hh0]; push_cast; ring
    rw [this]
    have : (0 : ℝ) ≤ h0 := by positivity
    nlinarith
  have hb0 := hbadb h0 hh0r
  have hb1 := hbadb h1 hh1r
  -- good samples have short bases
  set F := Finset.univ.filter (fun g' : Fin d → S =>
    HasShortBasis (preLattice K (Sum.elim (fun i => (g' i : G)) w)) T) with hF
  have hcover : (Finset.univ : Finset (Fin d → S)) ⊆ F ∪ bad h0 ∪ bad h1 := by
    intro g' _
    by_cases hg0 : g' ∈ bad h0
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hg0)
    by_cases hg1 : g' ∈ bad h1
    · exact Finset.mem_union_right _ hg1
    apply Finset.mem_union_left _ (Finset.mem_union_left _ _)
    have e0 : E h0 g' ≤ thr h0 := by
      have := hg0; simp only [hbad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
      exact this
    have e1 : E h1 g' ≤ thr h1 := by
      have := hg1; simp only [hbad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
      exact this
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, good_imp_short S K d b hm g' w' e0 e1⟩
  have hFcard : (Fintype.card S : ℝ) ^ d ≤ F.card + (bad h0).card + (bad h1).card := by
    have h1' := Finset.card_le_card hcover
    have h2' := Finset.card_union_le (F ∪ bad h0) (bad h1)
    have h3' := Finset.card_union_le F (bad h0)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h1'
    have : Fintype.card S ^ d ≤ F.card + (bad h0).card + (bad h1).card := by omega
    exact_mod_cast this
  -- the probability
  have hset : {g : Fin d → G | (∀ i, g i ∈ S) ∧
      HasShortBasis (preLattice K (Sum.elim g w)) T} =
      (fun g' : Fin d → S => fun i => (g' i : G)) '' (F : Set (Fin d → S)) := by
    ext g
    simp only [Set.mem_setOf_eq, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and, hF]
    constructor
    · rintro ⟨hgS, hgP⟩
      exact ⟨fun i => ⟨g i, hgS i⟩, hgP, rfl⟩
    · rintro ⟨g', hg', rfl⟩
      exact ⟨fun i => (g' i).2, hg'⟩
  have hinj : Function.Injective (fun g' : Fin d → S => fun i => (g' i : G)) := by
    intro x y hxy
    funext i
    exact Subtype.ext (congrFun hxy i)
  unfold probUnifSub
  rw [hset, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
  have hpow : (0 : ℝ) < (Fintype.card S : ℝ) ^ d := by positivity
  rw [le_div_iff₀ hpow]
  have : (1 - 2 * Real.exp (-2 * mr ^ 2)) * (Fintype.card S : ℝ) ^ d ≤ F.card := by
    nlinarith
  exact this
