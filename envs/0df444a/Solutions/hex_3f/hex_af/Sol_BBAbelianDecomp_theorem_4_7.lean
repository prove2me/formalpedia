-- Prove2me | solution 1 for BBAbelianDecomp.theorem_4_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:00:41.877492+00:00
-- url     : https://prove2.me/submissions/bd23051d-21cd-41b8-9ef7-fb106c0567b0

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

namespace P416

/-! ### Chernoff bound for i.i.d. uniform tuples (finite sums) -/

section chernoff

variable {G : Type} [Fintype G] [DecidableEq G]

lemma exp_le_cosh_add (l a : ℝ) (ha : |a| ≤ 1) :
    Real.exp (l * a) ≤ Real.cosh l + a * Real.sinh l := by
  have h1 : -1 ≤ a := (abs_le.mp ha).1
  have h2 : a ≤ 1 := (abs_le.mp ha).2
  have hc := convexOn_exp.2 (Set.mem_univ l) (Set.mem_univ (-l))
    (by linarith : (0 : ℝ) ≤ (1 + a) / 2) (by linarith : (0 : ℝ) ≤ (1 - a) / 2)
    (by ring : (1 + a) / 2 + (1 - a) / 2 = 1)
  simp only [smul_eq_mul] at hc
  have e1 : (1 + a) / 2 * l + (1 - a) / 2 * -l = l * a := by ring
  rw [e1] at hc
  have e2 : Real.cosh l + a * Real.sinh l =
      (1 + a) / 2 * Real.exp l + (1 - a) / 2 * Real.exp (-l) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  rw [e2]; exact hc

lemma sum_exp_le (a : G → ℝ) (ha : ∀ y, |a y| ≤ 1) (h0 : ∑ y, a y = 0) (l : ℝ) :
    ∑ y, Real.exp (l * a y) ≤ Fintype.card G * Real.exp (l ^ 2 / 2) := by
  calc ∑ y, Real.exp (l * a y) ≤ ∑ y, (Real.cosh l + a y * Real.sinh l) :=
        Finset.sum_le_sum fun y _ => exp_le_cosh_add l (a y) (ha y)
    _ = Fintype.card G * Real.cosh l := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, h0, zero_mul, add_zero, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
    _ ≤ Fintype.card G * Real.exp (l ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq l) (by positivity)

lemma chernoff (a : G → ℝ) (ha : ∀ y, |a y| ≤ 1) (h0 : ∑ y, a y = 0) (X : ℕ) (l : ℝ) (hl : 0 ≤ l)
    (t : ℝ) :
    ((Finset.univ.filter (fun y : Fin X → G => t ≤ ∑ i, a (y i))).card : ℝ) ≤
      (Fintype.card G : ℝ) ^ X * Real.exp (l ^ 2 * X / 2 - l * t) := by
  set B := Finset.univ.filter (fun y : Fin X → G => t ≤ ∑ i, a (y i)) with hB
  have h1 : (B.card : ℝ) * Real.exp (l * t) ≤ ∑ y : Fin X → G, Real.exp (l * ∑ i, a (y i)) := by
    calc (B.card : ℝ) * Real.exp (l * t) = ∑ _y ∈ B, Real.exp (l * t) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ B, Real.exp (l * ∑ i, a (y i)) := by
          refine Finset.sum_le_sum fun y hy => ?_
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hy).2 hl
      _ ≤ ∑ y : Fin X → G, Real.exp (l * ∑ i, a (y i)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => (Real.exp_pos _).le)
  have h2 : ∑ y : Fin X → G, Real.exp (l * ∑ i, a (y i)) = (∑ x, Real.exp (l * a x)) ^ X := by
    have : ∀ y : Fin X → G, Real.exp (l * ∑ i, a (y i)) = ∏ i, Real.exp (l * a (y i)) := by
      intro y; rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [this]
    rw [← Fintype.prod_sum (fun (_ : Fin X) x => Real.exp (l * a x)), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have h3 : (∑ x, Real.exp (l * a x)) ^ X ≤ ((Fintype.card G : ℝ) * Real.exp (l ^ 2 / 2)) ^ X :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (sum_exp_le a ha h0 l) X
  have h4 : ((Fintype.card G : ℝ) * Real.exp (l ^ 2 / 2)) ^ X =
      (Fintype.card G : ℝ) ^ X * Real.exp (l ^ 2 * X / 2) := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have h5 : (B.card : ℝ) * Real.exp (l * t) ≤ (Fintype.card G : ℝ) ^ X * Real.exp (l ^ 2 * X / 2) := by
    linarith [h1, h2 ▸ h3, h4]
  have h6 : Real.exp (l ^ 2 * X / 2 - l * t) = Real.exp (l ^ 2 * X / 2) / Real.exp (l * t) := by
    rw [Real.exp_sub]
  rw [h6, mul_div_assoc', le_div_iff₀ (Real.exp_pos _)]
  exact h5

end chernoff

end P416

namespace P416

section tail

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

lemma sum_char_eq_zero (ψ : AddChar G ℂ) (hψ : ψ ≠ 1) : ∑ y, ψ y = 0 := by
  rw [AddChar.sum_eq_ite, if_neg]; exact hψ

lemma norm_le_of_re_im (z : ℂ) (t : ℝ) (h1 : |z.re| ≤ t) (h2 : |z.im| ≤ t) :
    ‖z‖ ≤ Real.sqrt 2 * t := by
  have ht : 0 ≤ t := le_trans (abs_nonneg _) h1
  have hsq : ‖z‖ ^ 2 ≤ (Real.sqrt 2 * t) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by norm_num)]
    have a1 : z.re * z.re ≤ t ^ 2 := by
      have := mul_le_mul h1 h1 (abs_nonneg _) ht
      rw [← abs_mul] at this
      nlinarith [abs_nonneg (z.re * z.re), le_abs_self (z.re * z.re)]
    have a2 : z.im * z.im ≤ t ^ 2 := by
      have := mul_le_mul h2 h2 (abs_nonneg _) ht
      rw [← abs_mul] at this
      nlinarith [abs_nonneg (z.im * z.im), le_abs_self (z.im * z.im)]
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- tail bound for a nontrivial character sum over an i.i.d. uniform tuple -/
lemma tail_char (ψ : AddChar G ℂ) (hψ : ψ ≠ 1) (X : ℕ) (hX : 0 < X) (t : ℝ) (ht : 0 < t) :
    ((Finset.univ.filter (fun y : Fin X → G => Real.sqrt 2 * t < ‖∑ i, ψ (y i)‖)).card : ℝ) ≤
      4 * (Fintype.card G : ℝ) ^ X * Real.exp (-(t ^ 2 / (2 * X))) := by
  classical
  have hs := sum_char_eq_zero ψ hψ
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  set l := t / X with hl
  have hl0 : 0 ≤ l := by positivity
  have hexp : Real.exp (l ^ 2 * X / 2 - l * t) = Real.exp (-(t ^ 2 / (2 * X))) := by
    congr 1; rw [hl]; field_simp; ring
  -- the four real-valued functions
  have hb : ∀ (a : G → ℝ), (∀ y, |a y| ≤ 1) → ∑ y, a y = 0 →
      ((Finset.univ.filter (fun y : Fin X → G => t ≤ ∑ i, a (y i))).card : ℝ) ≤
        (Fintype.card G : ℝ) ^ X * Real.exp (-(t ^ 2 / (2 * X))) := by
    intro a ha h0
    rw [← hexp]; exact chernoff a ha h0 X l hl0 t
  have hre : ∑ y, (ψ y).re = 0 := by rw [← Complex.re_sum, hs]; rfl
  have him : ∑ y, (ψ y).im = 0 := by rw [← Complex.im_sum, hs]; rfl
  have hn : ∀ y, ‖ψ y‖ = 1 := fun y => AddChar.norm_apply ψ y
  have b1 := hb (fun y => (ψ y).re) (fun y => le_trans (Complex.abs_re_le_norm _) (hn y).le) hre
  have b2 := hb (fun y => -(ψ y).re) (fun y => by rw [abs_neg]; exact le_trans (Complex.abs_re_le_norm _) (hn y).le)
    (by rw [Finset.sum_neg_distrib, hre, neg_zero])
  have b3 := hb (fun y => (ψ y).im) (fun y => le_trans (Complex.abs_im_le_norm _) (hn y).le) him
  have b4 := hb (fun y => -(ψ y).im) (fun y => by rw [abs_neg]; exact le_trans (Complex.abs_im_le_norm _) (hn y).le)
    (by rw [Finset.sum_neg_distrib, him, neg_zero])
  set A1 := Finset.univ.filter (fun y : Fin X → G => t ≤ ∑ i, (fun y => (ψ y).re) (y i))
  set A2 := Finset.univ.filter (fun y : Fin X → G => t ≤ ∑ i, (fun y => -(ψ y).re) (y i))
  set A3 := Finset.univ.filter (fun y : Fin X → G => t ≤ ∑ i, (fun y => (ψ y).im) (y i))
  set A4 := Finset.univ.filter (fun y : Fin X → G => t ≤ ∑ i, (fun y => -(ψ y).im) (y i))
  have hsub : Finset.univ.filter (fun y : Fin X → G => Real.sqrt 2 * t < ‖∑ i, ψ (y i)‖) ⊆
      A1 ∪ A2 ∪ A3 ∪ A4 := by
    intro y hy
    have hy' := (Finset.mem_filter.mp hy).2
    by_contra hnot
    simp only [Finset.mem_union, not_or, A1, A2, A3, A4, Finset.mem_filter, Finset.mem_univ,
      true_and, not_le] at hnot
    obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := hnot
    rw [Finset.sum_neg_distrib] at n2 n4
    have e1 : (∑ i, ψ (y i)).re = ∑ i, (ψ (y i)).re := Complex.re_sum _ _
    have e2 : (∑ i, ψ (y i)).im = ∑ i, (ψ (y i)).im := Complex.im_sum _ _
    have h1 : |(∑ i, ψ (y i)).re| ≤ t := by rw [e1, abs_le]; constructor <;> linarith
    have h2 : |(∑ i, ψ (y i)).im| ≤ t := by rw [e2, abs_le]; constructor <;> linarith
    have := norm_le_of_re_im _ t h1 h2
    linarith
  have hc := Finset.card_le_card hsub
  have hu1 := Finset.card_union_le (A1 ∪ A2 ∪ A3) A4
  have hu2 := Finset.card_union_le (A1 ∪ A2) A3
  have hu3 := Finset.card_union_le A1 A2
  have : ((Finset.univ.filter (fun y : Fin X → G => Real.sqrt 2 * t < ‖∑ i, ψ (y i)‖)).card : ℝ) ≤
      A1.card + A2.card + A3.card + A4.card := by
    have : (Finset.univ.filter (fun y : Fin X → G => Real.sqrt 2 * t < ‖∑ i, ψ (y i)‖)).card ≤
        A1.card + A2.card + A3.card + A4.card := by omega
    exact_mod_cast this
  linarith

end tail

end P416

namespace P416

section subsets

variable {G : Type} [Fintype G] [DecidableEq G]

/-- the ordered enumerations of a set of size `X` -/
lemma card_fiber (X : ℕ) (𝒳 : Finset G) (h𝒳 : 𝒳.card = X) :
    (Finset.univ.filter (fun y : Fin X → G => Function.Injective y ∧ Finset.univ.image y = 𝒳)).card =
      X.factorial := by
  classical
  have e0 : Fin X ≃ 𝒳 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, h𝒳])).symm
  have hcard : (Finset.univ : Finset (Fin X ≃ 𝒳)).card = X.factorial := by
    rw [Finset.card_univ, Fintype.card_equiv e0, Fintype.card_fin]
  rw [← hcard]
  symm
  apply Finset.card_bij (fun (σ : Fin X ≃ 𝒳) _ => fun j => ((σ j : 𝒳) : G))
  · intro σ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro j j' h
      exact σ.injective (Subtype.ext h)
    · ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩; exact (σ j).2
      · intro hx; exact ⟨σ.symm ⟨x, hx⟩, by simp⟩
  · intro σ _ σ' _ h
    ext j
    have := congrFun h j
    simpa using this
  · intro y hy
    obtain ⟨hinj, him⟩ := (Finset.mem_filter.mp hy).2
    have hmem : ∀ j, y j ∈ 𝒳 := fun j => by rw [← him]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    let f : Fin X → 𝒳 := fun j => ⟨y j, hmem j⟩
    have hf : Function.Bijective f := by
      refine ⟨fun j j' h => hinj (congrArg Subtype.val h), ?_⟩
      rintro ⟨x, hx⟩
      rw [← him] at hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨j, rfl⟩
    exact ⟨Equiv.ofBijective f hf, Finset.mem_univ _, rfl⟩

open Classical in
lemma subset_count_le (X : ℕ) (B : Finset G → Prop) (B' : (Fin X → G) → Prop)
    (hB : ∀ y : Fin X → G, Function.Injective y → B (Finset.univ.image y) → B' y) :
    ((subsetsOfSize G X).filter B).card * X.factorial ≤ (Finset.univ.filter B').card := by
  set T := Finset.univ.filter (fun y : Fin X → G => Function.Injective y ∧ B (Finset.univ.image y))
    with hT
  have hTB : T ⊆ Finset.univ.filter B' := by
    intro y hy
    have := (Finset.mem_filter.mp hy).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB y this.1 this.2⟩
  have hmaps : ∀ y ∈ T, Finset.univ.image y ∈ (subsetsOfSize G X).filter B := by
    intro y hy
    have := (Finset.mem_filter.mp hy).2
    refine Finset.mem_filter.mpr ⟨?_, this.2⟩
    unfold subsetsOfSize
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ this.1, Finset.card_univ, Fintype.card_fin]
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  have hfib' : ∀ 𝒳 ∈ (subsetsOfSize G X).filter B,
      (T.filter (fun y => Finset.univ.image y = 𝒳)).card = X.factorial := by
    intro 𝒳 h𝒳
    have h𝒳' := Finset.mem_filter.mp h𝒳
    have hc : 𝒳.card = X := by
      have := h𝒳'.1; unfold subsetsOfSize at this; rw [Finset.mem_powersetCard] at this; exact this.2
    rw [← card_fiber X 𝒳 hc]
    congr 1
    ext y
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ h𝒳'.2⟩, h3⟩
  rw [Finset.sum_congr rfl hfib', Finset.sum_const, smul_eq_mul] at hfib
  rw [← hfib]
  exact Finset.card_le_card hTB

open Classical in
/-- the uniform `X`-subset is dominated by twice the i.i.d. tuple law when `2X² ≤ N` -/
lemma probSubset_le [Nonempty G] (X : ℕ) (hXN : 2 * X ^ 2 ≤ Fintype.card G) (B : Finset G → Prop)
    (B' : (Fin X → G) → Prop)
    (hB : ∀ y : Fin X → G, Function.Injective y → B (Finset.univ.image y) → B' y) :
    probSubset X B ≤ 2 * ((Finset.univ.filter B').card : ℝ) / (Fintype.card G : ℝ) ^ X := by
  set N := Fintype.card G with hN
  have hle := subset_count_le X B B' hB
  have hNpos : 0 < N := Fintype.card_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hXle : X ≤ N := by
    rcases Nat.eq_zero_or_pos X with h | h
    · omega
    · nlinarith
  have hsub_card : (subsetsOfSize G X).card = N.choose X := by
    unfold subsetsOfSize; rw [Finset.card_powersetCard, Finset.card_univ]
  have hchoose : 0 < N.choose X := Nat.choose_pos hXle
  have hdesc : (N.descFactorial X : ℝ) = X.factorial * N.choose X := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose N X
  have hdesc_ge : (N : ℝ) ^ X / 2 ≤ N.descFactorial X := by
    have h1 : ((N + 1 - X) ^ X : ℕ) ≤ N.descFactorial X := Nat.pow_sub_le_descFactorial N X
    have h1' : (((N + 1 - X : ℕ) : ℝ)) ^ X ≤ (N.descFactorial X : ℝ) := by exact_mod_cast h1
    have hcast : ((N + 1 - X : ℕ) : ℝ) = (N : ℝ) + 1 - X := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h2 : ((N : ℝ) - X) ^ X ≤ (((N + 1 - X : ℕ) : ℝ)) ^ X := by
      apply pow_le_pow_left₀ (by have : (X : ℝ) ≤ N := by exact_mod_cast hXle
                                 linarith)
      rw [hcast]; linarith
    have hXNr : 2 * (X : ℝ) ^ 2 ≤ N := by exact_mod_cast hXN
    have h3 : (N : ℝ) ^ X / 2 ≤ ((N : ℝ) - X) ^ X := by
      have e : (N : ℝ) - X = N * (1 + (-(X / N))) := by field_simp; ring
      rw [e, mul_pow]
      have hb := one_add_le_pow_of_two_add_nonneg (a := -((X : ℝ) / N)) (by
        have : (X : ℝ) / N ≤ 1 := by
          rw [div_le_one hNr]; exact_mod_cast hXle
        linarith) X
      have h4 : (1 : ℝ) / 2 ≤ 1 + (X : ℝ) * (-((X : ℝ) / N)) := by
        have : (X : ℝ) * (X / N) ≤ 1 / 2 := by
          rw [mul_div_assoc', div_le_iff₀ hNr]; nlinarith
        linarith
      have hp : (0 : ℝ) ≤ (N : ℝ) ^ X := by positivity
      nlinarith
    linarith
  unfold probSubset
  rw [hsub_card]
  have hfB : (((subsetsOfSize G X).filter B).card : ℝ) * X.factorial ≤
      ((Finset.univ.filter B').card : ℝ) := by exact_mod_cast hle
  have hfac : (0 : ℝ) < X.factorial := by exact_mod_cast Nat.factorial_pos X
  have hcr : (0 : ℝ) < N.choose X := by exact_mod_cast hchoose
  rw [div_le_div_iff₀ hcr (by positivity)]
  have hdesc_pos : (0 : ℝ) < N.descFactorial X := by rw [hdesc]; positivity
  -- `#B · N^X ≤ 2 #B · desc / X! ... `
  have key : (((subsetsOfSize G X).filter B).card : ℝ) * (N : ℝ) ^ X ≤
      2 * ((Finset.univ.filter B').card : ℝ) * N.choose X := by
    have h5 : (((subsetsOfSize G X).filter B).card : ℝ) * (N : ℝ) ^ X ≤
        (((subsetsOfSize G X).filter B).card : ℝ) * (2 * N.descFactorial X) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    rw [hdesc] at h5
    nlinarith
  linarith

end subsets

end P416

namespace P416

section bad

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

open Classical in
/-- the probability that some nontrivial character has a large sum over `𝒳` -/
lemma prob_bad_le (X : ℕ) (hX : 0 < X) (hXN : 2 * X ^ 2 ≤ Fintype.card G) (t : ℝ) (ht : 0 < t) :
    probSubset X (fun 𝒳 : Finset G => ∃ ψ : AddChar G ℂ, ψ ≠ 1 ∧
        Real.sqrt 2 * t < ‖∑ x ∈ 𝒳, ψ x‖) ≤
      8 * Fintype.card G * Real.exp (-(t ^ 2 / (2 * X))) := by
  set B' : (Fin X → G) → Prop := fun y => ∃ ψ : AddChar G ℂ, ψ ≠ 1 ∧
    Real.sqrt 2 * t < ‖∑ i, ψ (y i)‖ with hB'
  have hle := probSubset_le X hXN (fun 𝒳 : Finset G => ∃ ψ : AddChar G ℂ, ψ ≠ 1 ∧
      Real.sqrt 2 * t < ‖∑ x ∈ 𝒳, ψ x‖) B' (by
    intro y hy ⟨ψ, hψ, hlt⟩
    refine ⟨ψ, hψ, ?_⟩
    rwa [Finset.sum_image (fun i _ j _ h => hy h)] at hlt)
  refine le_trans hle ?_
  have hNr : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hpow : (0 : ℝ) < (Fintype.card G : ℝ) ^ X := by positivity
  haveI : Fintype (AddChar G ℂ) := Fintype.ofFinite _
  have hsub : Finset.univ.filter B' ⊆ (Finset.univ.filter (fun ψ : AddChar G ℂ => ψ ≠ 1)).biUnion
      (fun ψ => Finset.univ.filter (fun y : Fin X → G => Real.sqrt 2 * t < ‖∑ i, ψ (y i)‖)) := by
    intro y hy
    obtain ⟨ψ, hψ, hlt⟩ := (Finset.mem_filter.mp hy).2
    exact Finset.mem_biUnion.mpr ⟨ψ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hψ⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_biUnion_le (s := Finset.univ.filter (fun ψ : AddChar G ℂ => ψ ≠ 1))
    (t := fun ψ => Finset.univ.filter (fun y : Fin X → G => Real.sqrt 2 * t < ‖∑ i, ψ (y i)‖))
  have hc3 : ((Finset.univ.filter B').card : ℝ) ≤
      ∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar G ℂ => ψ ≠ 1),
        ((Finset.univ.filter (fun y : Fin X → G => Real.sqrt 2 * t < ‖∑ i, ψ (y i)‖)).card : ℝ) := by
    exact_mod_cast le_trans hc1 hc2
  have hc4 : ∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar G ℂ => ψ ≠ 1),
        ((Finset.univ.filter (fun y : Fin X → G => Real.sqrt 2 * t < ‖∑ i, ψ (y i)‖)).card : ℝ) ≤
      ∑ _ψ ∈ Finset.univ.filter (fun ψ : AddChar G ℂ => ψ ≠ 1),
        4 * (Fintype.card G : ℝ) ^ X * Real.exp (-(t ^ 2 / (2 * X))) :=
    Finset.sum_le_sum fun ψ hψ => tail_char ψ (Finset.mem_filter.mp hψ).2 X hX t ht
  have hc5 : ((Finset.univ.filter (fun ψ : AddChar G ℂ => ψ ≠ 1)).card : ℝ) ≤ Fintype.card G := by
    have := Finset.card_filter_le (Finset.univ : Finset (AddChar G ℂ)) (fun ψ => ψ ≠ 1)
    have hcA' : Nat.card (AddChar G ℂ) = Fintype.card G := by
      have := @AddChar.card_eq G _ _
      rw [Nat.card_eq_fintype_card]
      convert this
    have hcA : Fintype.card (AddChar G ℂ) = Fintype.card G := by
      rw [Fintype.card_eq_nat_card]; exact hcA'
    rw [Finset.card_univ, hcA] at this
    exact_mod_cast this
  rw [Finset.sum_const, nsmul_eq_mul] at hc4
  have hE : 0 ≤ 4 * (Fintype.card G : ℝ) ^ X * Real.exp (-(t ^ 2 / (2 * X))) := by positivity
  have hfin : ((Finset.univ.filter B').card : ℝ) ≤
      Fintype.card G * (4 * (Fintype.card G : ℝ) ^ X * Real.exp (-(t ^ 2 / (2 * X)))) := by
    calc ((Finset.univ.filter B').card : ℝ) ≤ _ := le_trans hc3 hc4
      _ ≤ _ := mul_le_mul_of_nonneg_right hc5 hE
  rw [div_le_iff₀ hpow]
  have e : 8 * (Fintype.card G : ℝ) * Real.exp (-(t ^ 2 / (2 * X))) * (Fintype.card G : ℝ) ^ X =
      2 * (Fintype.card G * (4 * (Fintype.card G : ℝ) ^ X * Real.exp (-(t ^ 2 / (2 * X))))) := by ring
  rw [e]
  have := mul_le_mul_of_nonneg_left hfin (by norm_num : (0 : ℝ) ≤ 2)
  convert this using 4
  ext y; simp only [Finset.mem_filter]

end bad

end P416

namespace P416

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


lemma normSq_fchi_eq (χ : AddChar A ℂ) (h : ℕ) (x : A) :
    ((‖fchi χ h x‖ ^ 2 : ℝ) : ℂ) =
      ∑ u ∈ Finset.Icc (-(h : ℤ)) h, ∑ v ∈ Finset.Icc (-(h : ℤ)) h, (χ ^ (u - v)) x := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  unfold fchi
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [AddChar.zpow_apply, map_zpow₀, ← AddChar.inv_apply_eq_conj, inv_zpow', ← zpow_add₀ (chi_ne_zero χ x),
    sub_eq_add_neg]

end charsum

end P416

namespace P416

section good

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

lemma card_Icc_real (h : ℕ) : ((Finset.Icc (-(h : ℤ)) h).card : ℝ) = 2 * h + 1 := by
  rw [Int.card_Icc]
  have : ((h : ℤ) + 1 - -(h : ℤ)).toNat = 2 * h + 1 := by omega
  rw [this]; push_cast; ring

lemma sum_normSq_on_good (𝒳 : Finset G) (X : ℕ) (hX : 𝒳.card = X) (δ : ℝ) (hδ : 0 ≤ δ)
    (hgood : ∀ ψ : AddChar G ℂ, ψ ≠ 1 → ‖∑ x ∈ 𝒳, ψ x‖ ≤ X * δ) (χ : AddChar G ℂ) (h : ℕ) :
    ∑ y ∈ 𝒳, ‖fchi χ h y‖ ^ 2 ≤
      X * ((2 * h + 1) * (2 * h / orderOf χ + 1) + (2 * h + 1) ^ 2 * δ) := by
  classical
  have ho : 1 ≤ orderOf χ := orderOf_pos χ
  have hC : ((∑ y ∈ 𝒳, ‖fchi χ h y‖ ^ 2 : ℝ) : ℂ) =
      ∑ u ∈ Finset.Icc (-(h : ℤ)) h, ∑ v ∈ Finset.Icc (-(h : ℤ)) h, ∑ y ∈ 𝒳, (χ ^ (u - v)) y := by
    rw [Complex.ofReal_sum]
    simp_rw [normSq_fchi_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
  have hreal : (∑ y ∈ 𝒳, ‖fchi χ h y‖ ^ 2 : ℝ) = ‖((∑ y ∈ 𝒳, ‖fchi χ h y‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
  rw [hreal, hC]
  have hterm : ∀ u v : ℤ, ‖∑ y ∈ 𝒳, (χ ^ (u - v)) y‖ ≤
      if (orderOf χ : ℤ) ∣ u - v then (X : ℝ) else X * δ := by
    intro u v
    split_ifs with hd
    · have h1 : χ ^ (u - v) = 1 := (orderOf_dvd_iff_zpow_eq_one).mp hd
      rw [h1]
      simp only [AddChar.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one, hX]
      simp
    · apply hgood
      intro h1
      exact hd ((orderOf_dvd_iff_zpow_eq_one).mpr h1)
  calc ‖∑ u ∈ Finset.Icc (-(h : ℤ)) h, ∑ v ∈ Finset.Icc (-(h : ℤ)) h, ∑ y ∈ 𝒳, (χ ^ (u - v)) y‖
      ≤ ∑ u ∈ Finset.Icc (-(h : ℤ)) h, ∑ v ∈ Finset.Icc (-(h : ℤ)) h,
          ‖∑ y ∈ 𝒳, (χ ^ (u - v)) y‖ := by
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun u _ => norm_sum_le _ _)
    _ ≤ ∑ u ∈ Finset.Icc (-(h : ℤ)) h, ∑ v ∈ Finset.Icc (-(h : ℤ)) h,
          (if (orderOf χ : ℤ) ∣ u - v then (X : ℝ) else X * δ) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hterm u v
    _ ≤ ∑ _u ∈ Finset.Icc (-(h : ℤ)) h, ((X : ℝ) * (2 * h / orderOf χ + 1) + X * δ * (2 * h + 1)) := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        have h1 := count_residue (orderOf χ) ho h u
        have h2 : (((Finset.Icc (-(h : ℤ)) h).filter (fun v => ¬ (orderOf χ : ℤ) ∣ u - v)).card : ℝ) ≤
            2 * h + 1 := by
          rw [← card_Icc_real h]; exact_mod_cast Finset.card_filter_le _ _
        have hX0 : (0 : ℝ) ≤ X := by positivity
        have hXδ : (0 : ℝ) ≤ X * δ := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h1 hX0, mul_le_mul_of_nonneg_left h2 hXδ]
    _ = X * ((2 * h + 1) * (2 * h / orderOf χ + 1) + (2 * h + 1) ^ 2 * δ) := by
        rw [Finset.sum_const, nsmul_eq_mul, card_Icc_real]; ring

end good

end P416

namespace P416

section cond

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

lemma good_numeric (h : ℕ) (hh1 : 1 ≤ h) (δ : ℝ) (hδ : 0 < δ) (o : ℕ) (ho : 1 / δ ≤ o)
    (hh : 1 / δ ≤ h) :
    (2 * h + 1) * (2 * h / o + 1) + (2 * (h : ℝ) + 1) ^ 2 * δ ≤ 18 * h ^ 2 * δ := by
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh1
  have ho0 : (0 : ℝ) < o := lt_of_lt_of_le (by positivity) ho
  have h1 : 2 * (h : ℝ) / o ≤ 2 * h * δ := by
    rw [div_le_iff₀ ho0]
    have : 1 ≤ δ * o := by rw [div_le_iff₀ hδ] at ho; linarith
    nlinarith
  have h2 : (1 : ℝ) ≤ h * δ := by rw [div_le_iff₀ hδ] at hh; linarith
  have h3 : 2 * (h : ℝ) / o + 1 ≤ 3 * h * δ := by linarith
  have h4 : 2 * (h : ℝ) + 1 ≤ 3 * h := by linarith
  have h5 : (2 * (h : ℝ) + 1) * (2 * h / o + 1) ≤ 3 * h * (3 * h * δ) := by
    apply mul_le_mul h4 h3 (by positivity) (by positivity)
  have h6 : (2 * (h : ℝ) + 1) ^ 2 * δ ≤ (3 * h) ^ 2 * δ := by
    apply mul_le_mul_of_nonneg_right _ hδ.le
    exact pow_le_pow_left₀ (by positivity) h4 2
  nlinarith

lemma Fchi_zero (χ : AddChar G ℂ) (h : ℕ) {d : ℕ} (x : Fin d → G) :
    Fchi χ h x (Fin.elim0 : Fin 0 → G) = ∏ i, fchi χ h (x i) := by
  unfold Fchi; rw [Fin.prod_univ_zero, mul_one]; rfl

lemma condExp_re (𝒳 : Finset G) (X d : ℕ) (hX : 𝒳.card = X) (χ : AddChar G ℂ) (h : ℕ) :
    (condExp d 𝒳 (fun g => ((‖Fchi χ h g (Fin.elim0 : Fin 0 → G)‖ ^ 2 : ℝ) : ℂ))).re =
      (∑ y ∈ 𝒳, ‖fchi χ h y‖ ^ 2) ^ d / (X : ℝ) ^ d := by
  unfold condExp
  have hs : ∑ x ∈ Fintype.piFinset (fun _ : Fin d => 𝒳),
      ((‖Fchi χ h x (Fin.elim0 : Fin 0 → G)‖ ^ 2 : ℝ) : ℂ) =
      (((∑ y ∈ 𝒳, ‖fchi χ h y‖ ^ 2) ^ d : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sum]
    congr 1
    simp only [Fchi, fchi, Fin.prod_univ_zero, mul_one, norm_prod, ← Finset.prod_pow]
    rw [← Finset.prod_univ_sum (fun (_ : Fin d) => 𝒳)
      (fun _ y => ‖∑ v ∈ Finset.Icc (-(h : ℤ)) h, χ y ^ v‖ ^ 2)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hs, hX]
  have : (1 / ((X : ℂ) ^ d)) = (((1 / ((X : ℝ) ^ d)) : ℝ) : ℂ) := by push_cast; rfl
  rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

lemma condExp_bound (𝒳 : Finset G) (X d : ℕ) (hX : 𝒳.card = X) (hXpos : 0 < X) (δ : ℝ)
    (hδ : 0 < δ) (hgood : ∀ ψ : AddChar G ℂ, ψ ≠ 1 → ‖∑ x ∈ 𝒳, ψ x‖ ≤ X * δ)
    (χ : AddChar G ℂ) (h : ℕ) (hh1 : 1 ≤ h) (hord : 1 / δ ≤ orderOf χ) (hh : 1 / δ ≤ h) :
    (condExp d 𝒳 (fun g => ((‖Fchi χ h g (Fin.elim0 : Fin 0 → G)‖ ^ 2 : ℝ) : ℂ))).re ≤
      (18 * h ^ 2 * δ) ^ d := by
  rw [condExp_re 𝒳 X d hX χ h]
  have hS := sum_normSq_on_good 𝒳 X hX δ hδ.le hgood χ h
  have hn := good_numeric h hh1 δ hδ (orderOf χ) hord hh
  have hXr : (0 : ℝ) < X := by exact_mod_cast hXpos
  have hS' : ∑ y ∈ 𝒳, ‖fchi χ h y‖ ^ 2 ≤ X * (18 * h ^ 2 * δ) :=
    le_trans hS (mul_le_mul_of_nonneg_left hn hXr.le)
  rw [div_le_iff₀ (by positivity), ← mul_pow, mul_comm _ (X : ℝ)]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hS' d

end cond

end P416

namespace P416

section numerics

lemma log_le_four_qroot (n : ℝ) (hn : 0 < n) :
    Real.log n ≤ 4 * Real.sqrt (Real.sqrt n) := by
  set q := Real.sqrt (Real.sqrt n) with hq
  have hq0 : 0 < q := by positivity
  have hq4 : q ^ 4 = n := by
    rw [hq, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity),
      Real.sq_sqrt hn.le]
  have h1 : Real.log n = 4 * Real.log q := by
    rw [← hq4, Real.log_pow]; push_cast; ring
  have h2 := Real.log_le_sub_one_of_pos hq0
  rw [h1]; linarith

/-- `16 n^{1000√n} ≤ 2^n` for `n ≥ 6000⁴` -/
lemma num_C (n : ℕ) (hn : (6000 : ℝ) ^ 4 ≤ n) :
    16 * Real.exp (1000 * Real.sqrt n * Real.log n) ≤ (2 : ℝ) ^ n := by
  have hn0 : (0 : ℝ) < n := by linarith [show (0 : ℝ) < 6000 ^ 4 by norm_num]
  set q := Real.sqrt (Real.sqrt n) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hq4 : q ^ 4 = n := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hq2, Real.sq_sqrt hn0.le]
  have hq6000 : (6000 : ℝ) ≤ q := by
    by_contra h
    push_neg at h
    have : q ^ 4 < 6000 ^ 4 := pow_lt_pow_left₀ h hq0 (by norm_num)
    linarith
  have hL := log_le_four_qroot n hn0
  rw [← hq] at hL
  have h2 : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hl2 : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h16 : (16 : ℝ) = Real.exp (Real.log 16) := (Real.exp_log (by norm_num)).symm
  have hl16 : Real.log 16 < 3 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h5 := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num : (3 : ℕ) ≠ 0)
    rw [h3]; norm_num at h5 ⊢; linarith
  rw [h2, h16, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : Real.sqrt n = q ^ 2 := hq2.symm
  rw [hsq]
  have h3 : 1000 * q ^ 2 * Real.log n ≤ 4000 * q ^ 3 := by
    have : 0 ≤ q ^ 2 := by positivity
    nlinarith
  have h4 : 4000 * q ^ 3 + 3 ≤ 0.69 * q ^ 4 := by
    have hq3 : 0 ≤ q ^ 3 := by positivity
    nlinarith
  have h5 : 0.69 * (n : ℝ) ≤ n * Real.log 2 := by
    nlinarith
  rw [hq4] at h4
  linarith

/-- `48 n e^{20 d} ≤ n^{500√n}` -/
lemma num_D (n : ℕ) (c : ℝ) (hc : 0 < c) (hn : (45 + 29 * c) ^ 2 ≤ n) (hn3 : 3 ≤ n) :
    48 * n * Real.exp (20 * (dParam n c : ℝ)) ≤ Real.exp (500 * Real.sqrt n * Real.log n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hL1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    have := Real.exp_one_lt_d9; linarith
  have hsq : 45 + 29 * c ≤ Real.sqrt n := by
    rw [show 45 + 29 * c = Real.sqrt ((45 + 29 * c) ^ 2) by rw [Real.sqrt_sq (by linarith)]]
    exact Real.sqrt_le_sqrt hn
  -- bound on `d`
  have hl2 : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlog2 : log2 n ≤ 1.45 * Real.log n := by
    unfold log2
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith
  have hlog2nn : 0 ≤ c * log2 n := by
    apply mul_nonneg hc.le
    unfold log2; exact Real.logb_nonneg (by norm_num) (by linarith)
  have hd : (dParam n c : ℝ) ≤ Real.sqrt n + 2 + 1.45 * c * Real.log n := by
    unfold dParam
    push_cast
    have h1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg (n : ℝ))
    have h2 := Nat.ceil_lt_add_one hlog2nn
    nlinarith
  have h48 : (48 : ℝ) * n = Real.exp (Real.log 48 + Real.log n) := by
    rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hn0]
  have hl48 : Real.log 48 < 4 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h5 := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num : (4 : ℕ) ≠ 0)
    rw [h4]; norm_num at h5 ⊢; linarith
  rw [h48, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hs0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hL1 hs0, mul_le_mul_of_nonneg_right hsq (by linarith : (0:ℝ) ≤ Real.log n)]

/-- `N (√18)^d e^{−5d²} ≤ e^{−4d²}` for `N ≤ 2^{d²}`, `d ≥ 5` -/
lemma num_E (d : ℕ) (hd : 5 ≤ d) (N : ℝ) (hN : N ≤ (2 : ℝ) ^ (d ^ 2)) (hN0 : 0 ≤ N) :
    N * (Real.sqrt 18 ^ d * Real.exp (-(5 * (d : ℝ) ^ 2))) ≤ Real.exp (-4 * (d : ℝ) ^ 2) := by
  have hdr : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (2 : ℝ) ^ (d ^ 2) ≤ Real.exp (0.7 * (d : ℝ) ^ 2) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have := Real.log_two_lt_d9
    push_cast
    have : (0 : ℝ) ≤ (d : ℝ) ^ 2 := by positivity
    nlinarith
  have h18 : Real.sqrt 18 ^ d ≤ Real.exp (1.5 * d) := by
    have : Real.sqrt 18 ≤ Real.exp 1.5 := by
      rw [Real.sqrt_le_left (by positivity)]
      have h3 : Real.exp 1.5 ^ 2 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      have h4 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h5 := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num : (3 : ℕ) ≠ 0)
      rw [h4]; norm_num at h5 ⊢; linarith
    calc Real.sqrt 18 ^ d ≤ Real.exp 1.5 ^ d := pow_le_pow_left₀ (Real.sqrt_nonneg _) this d
      _ = Real.exp (1.5 * d) := by rw [← Real.exp_nat_mul]; ring_nf
  calc N * (Real.sqrt 18 ^ d * Real.exp (-(5 * (d : ℝ) ^ 2)))
      ≤ Real.exp (0.7 * (d : ℝ) ^ 2) * (Real.exp (1.5 * d) * Real.exp (-(5 * (d : ℝ) ^ 2))) := by
        apply mul_le_mul (le_trans hN h2) _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right h18 (by positivity)
    _ = Real.exp (0.7 * (d : ℝ) ^ 2 + 1.5 * d - 5 * (d : ℝ) ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-4 * (d : ℝ) ^ 2) := by
        apply Real.exp_le_exp.mpr; nlinarith

end numerics

end P416

namespace P416

section assembly

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

open Classical in
lemma probSubset_compl (X : ℕ) (hXN : X ≤ Fintype.card G) (E B : Finset G → Prop)
    (hEB : ∀ 𝒳 ∈ subsetsOfSize G X, ¬ B 𝒳 → E 𝒳) :
    1 - probSubset X B ≤ probSubset X E := by
  unfold probSubset
  have hpos : (0 : ℝ) < (subsetsOfSize G X).card := by
    unfold subsetsOfSize
    rw [Finset.card_powersetCard, Finset.card_univ]
    exact_mod_cast Nat.choose_pos hXN
  have h1 := Finset.card_filter_add_card_filter_not (s := subsetsOfSize G X) (fun 𝒳 => B 𝒳)
  have h2 : (subsetsOfSize G X).filter (fun 𝒳 => ¬ B 𝒳) ⊆ (subsetsOfSize G X).filter E := by
    intro 𝒳 h𝒳
    have := Finset.mem_filter.mp h𝒳
    exact Finset.mem_filter.mpr ⟨this.1, hEB 𝒳 this.1 this.2⟩
  have h3 := Finset.card_le_card h2
  rw [one_sub_div hpos.ne', div_le_div_iff_of_pos_right hpos]
  have h4 : ((subsetsOfSize G X).card : ℝ) - ((subsetsOfSize G X).filter B).card =
      ((subsetsOfSize G X).filter (fun 𝒳 => ¬ B 𝒳)).card := by
    rw [← h1]; push_cast; ring
  rw [h4]
  exact_mod_cast h3

end assembly

section nums2

lemma fail_num (N n : ℕ) (hN0 : 0 < N) (hN : (N : ℝ) ≤ (2 : ℝ) ^ n) (hn3 : 10 ≤ n) (Y : ℝ)
    (hY : 12 * (n : ℝ) ≤ Y) : 8 * (N : ℝ) * Real.exp (-Y) ≤ (N : ℝ) ^ (-15 : ℤ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hn3r : (10 : ℝ) ≤ n := by exact_mod_cast hn3
  have h5 : (N : ℝ) ^ 16 ≤ ((2 : ℝ) ^ n) ^ 16 := pow_le_pow_left₀ hNr.le hN 16
  have h6 : ((2 : ℝ) ^ n) ^ 16 = Real.exp (16 * n * Real.log 2) := by
    rw [← pow_mul, ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul,
      Real.exp_log (by norm_num)]
    push_cast; ring_nf
  have h7 : (8 : ℝ) ≤ Real.exp (0.9 * n) := by
    have h8 := Real.add_one_le_exp (0.9 * (n : ℝ))
    have h9 : Real.exp (0.9 * (n : ℝ)) = Real.exp (0.3 * n) ^ 3 := by
      rw [← Real.exp_nat_mul]; ring_nf
    have h10 := Real.add_one_le_exp (0.3 * (n : ℝ))
    have h11 : (4 : ℝ) ≤ Real.exp (0.3 * n) := by linarith
    rw [h9]
    have := pow_le_pow_left₀ (by norm_num) h11 3
    norm_num at this ⊢
    linarith
  have hl2 := Real.log_two_lt_d9
  have h12 : 0.9 * (n : ℝ) + 16 * n * Real.log 2 ≤ 12 * n := by nlinarith
  have h4 : 8 * (N : ℝ) ^ 16 ≤ Real.exp (12 * n) := by
    calc 8 * (N : ℝ) ^ 16 ≤ Real.exp (0.9 * n) * Real.exp (16 * n * Real.log 2) := by
          rw [← h6]; exact mul_le_mul h7 h5 (by positivity) (by positivity)
      _ = Real.exp (0.9 * n + 16 * n * Real.log 2) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (12 * n) := Real.exp_le_exp.mpr h12
  have h3 : Real.exp (-Y) ≤ Real.exp (-(12 * n)) := Real.exp_le_exp.mpr (by linarith)
  have hN15 : (N : ℝ) ^ (-15 : ℤ) = 1 / (N : ℝ) ^ 15 := by
    rw [zpow_neg, zpow_ofNat, one_div]
  rw [hN15, le_div_iff₀ (by positivity)]
  have he : Real.exp (12 * (n : ℝ)) * Real.exp (-(12 * n)) = 1 := by
    rw [← Real.exp_add]; simp
  calc 8 * (N : ℝ) * Real.exp (-Y) * (N : ℝ) ^ 15
      ≤ 8 * (N : ℝ) * Real.exp (-(12 * n)) * (N : ℝ) ^ 15 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 8 * (N : ℝ) ^ 16 * Real.exp (-(12 * n)) := by ring
    _ ≤ Real.exp (12 * n) * Real.exp (-(12 * n)) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = 1 := he

lemma twelve_num (n d : ℝ) (X : ℝ) (hX : 48 * n * Real.exp (20 * d) ≤ X) :
    12 * n ≤ X * Real.exp (-(20 * d)) / 4 := by
  have he : Real.exp (20 * d) * Real.exp (-(20 * d)) = 1 := by rw [← Real.exp_add]; simp
  have := mul_le_mul_of_nonneg_right hX (Real.exp_pos (-(20 * d))).le
  have e2 : 48 * n * Real.exp (20 * d) * Real.exp (-(20 * d)) = 48 * n := by
    rw [mul_assoc, he, mul_one]
  rw [e2] at this
  linarith

lemma t2_eq (X δ : ℝ) (hX : 0 < X) (d : ℝ) (hδ : δ = Real.exp (-(10 * d))) :
    (X * δ / Real.sqrt 2) ^ 2 / (2 * X) = X * Real.exp (-(20 * d)) / 4 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd : δ ^ 2 = Real.exp (-(20 * d)) := by
    rw [hδ, ← Real.exp_nat_mul]; ring_nf
  rw [div_pow, mul_pow, hs, hd]
  field_simp
  ring

lemma X_sq_num (X E P N : ℝ) (hE1 : 1 ≤ E) (hX : X ≤ 2 * E) (hX0 : 0 ≤ X)
    (hP : 16 * E ^ 2 ≤ P) (hPN : P < 2 * N) : 2 * X ^ 2 ≤ N := by
  have : X ^ 2 ≤ 4 * E ^ 2 := by nlinarith
  linarith

end nums2

end P416

namespace P416

section goodE

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

lemma card_addChar_eq : Nat.card (AddChar G ℂ) = Fintype.card G := by
  have := @AddChar.card_eq G _ _
  rw [Nat.card_eq_fintype_card]
  convert this

lemma good_imp_E (𝒳 : Finset G) (X d : ℕ) (hcard : 𝒳.card = X) (hXpos : 0 < X) (hd5 : 5 ≤ d)
    (hNd : (Fintype.card G : ℝ) ≤ (2 : ℝ) ^ (d ^ 2))
    (hgood : ∀ ψ : AddChar G ℂ, ψ ≠ 1 → ‖∑ x ∈ 𝒳, ψ x‖ ≤ X * Real.exp (-(10 * (d : ℝ))))
    (K : AddSubgroup G) (M : ℕ) :
    ∀ h : ℕ, Real.exp (31 * (d : ℝ)) ≤ h →
      ∑ᶠ χ ∈ {χ : AddChar G ℂ | χ ∈ charA M K ∧ Real.exp (10 * (d : ℝ)) ≤ (orderOf χ : ℝ)},
        Real.sqrt (condExp d 𝒳
          (fun g => ((‖Fchi χ h g (Fin.elim0 : Fin 0 → G)‖ ^ 2 : ℝ) : ℂ))).re ≤
      1 * (h : ℝ) ^ d * Real.exp (-4 * (d : ℝ) ^ 2) := by
  intro h hh
  set δ := Real.exp (-(10 * (d : ℝ))) with hδdef
  have hδ : 0 < δ := Real.exp_pos _
  have hδinv : 1 / δ = Real.exp (10 * (d : ℝ)) := by rw [hδdef, Real.exp_neg, one_div, inv_inv]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hh1 : 1 ≤ h := by
    have : (1 : ℝ) ≤ Real.exp (31 * (d : ℝ)) := Real.one_le_exp (by positivity)
    exact_mod_cast le_trans this hh
  have hhδ : 1 / δ ≤ h := by
    rw [hδinv]
    exact le_trans (Real.exp_le_exp.mpr (by linarith)) hh
  set B : ℝ := (h : ℝ) ^ d * (Real.sqrt 18 ^ d * Real.exp (-(5 * (d : ℝ) ^ 2))) with hB
  have hB0 : 0 ≤ B := by positivity
  have hterm : ∀ χ ∈ {χ : AddChar G ℂ | χ ∈ charA M K ∧ Real.exp (10 * (d : ℝ)) ≤ (orderOf χ : ℝ)},
      Real.sqrt (condExp d 𝒳
        (fun g => ((‖Fchi χ h g (Fin.elim0 : Fin 0 → G)‖ ^ 2 : ℝ) : ℂ))).re ≤ B := by
    intro χ hχ
    have hord : 1 / δ ≤ orderOf χ := by rw [hδinv]; exact hχ.2
    have hb := condExp_bound 𝒳 X d hcard hXpos δ hδ hgood χ h hh1 hord hhδ
    refine le_trans (Real.sqrt_le_sqrt hb) ?_
    set y : ℝ := Real.sqrt 18 * h * Real.exp (-(5 * (d : ℝ))) with hy
    have hy0 : 0 ≤ y := by positivity
    have hy2 : y ^ 2 = 18 * (h : ℝ) ^ 2 * δ := by
      rw [hy, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), hδdef, ← Real.exp_nat_mul]
      ring_nf
    have hyd : (18 * (h : ℝ) ^ 2 * δ) ^ d = (y ^ d) ^ 2 := by
      rw [← hy2, ← pow_mul, ← pow_mul, mul_comm]
    rw [hyd, Real.sqrt_sq (by positivity), hB, hy, mul_pow, mul_pow, ← Real.exp_nat_mul]
    have : (d : ℝ) * -(5 * (d : ℝ)) = -(5 * (d : ℝ) ^ 2) := by ring
    rw [this]
    ring_nf
    exact le_rfl
  haveI : Fintype (AddChar G ℂ) := Fintype.ofFinite _
  set SA := {χ : AddChar G ℂ | χ ∈ charA M K ∧ Real.exp (10 * (d : ℝ)) ≤ (orderOf χ : ℝ)}
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite SA)]
  have hcardS : (((Set.toFinite SA).toFinset).card : ℝ) ≤ Fintype.card G := by
    have h1 := Finset.card_le_univ ((Set.toFinite SA).toFinset)
    have h2 : Fintype.card (AddChar G ℂ) = Fintype.card G := by
      rw [Fintype.card_eq_nat_card]; exact card_addChar_eq
    rw [h2] at h1
    exact_mod_cast h1
  calc ∑ χ ∈ (Set.toFinite SA).toFinset, Real.sqrt (condExp d 𝒳
          (fun g => ((‖Fchi χ h g (Fin.elim0 : Fin 0 → G)‖ ^ 2 : ℝ) : ℂ))).re
      ≤ ∑ _χ ∈ (Set.toFinite SA).toFinset, B :=
        Finset.sum_le_sum fun χ hχ => hterm χ ((Set.Finite.mem_toFinset _).mp hχ)
    _ = ((Set.toFinite SA).toFinset).card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Fintype.card G * B := mul_le_mul_of_nonneg_right hcardS hB0
    _ = (h : ℝ) ^ d * (Fintype.card G * (Real.sqrt 18 ^ d * Real.exp (-(5 * (d : ℝ) ^ 2)))) := by
        rw [hB]; ring
    _ ≤ (h : ℝ) ^ d * Real.exp (-4 * (d : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (num_E d hd5 _ hNd (by positivity)) (by positivity)
    _ = 1 * (h : ℝ) ^ d * Real.exp (-4 * (d : ℝ) ^ 2) := by ring

end goodE

end P416

namespace T47

open C48

section ambient

variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] (J : AddSubgroup A)

open Classical in
lemma count_transfer_A {d b : ℕ} (g : Fin d → A) (w : Fin b → A) (h : ℕ) :
    ((box (Fin d ⊕ Fin b) h).filter (fun z => z ∈ preLattice J (Sum.elim g w))).card =
      ((box (Fin (d + b)) h).filter (fun z => z ∈ LMd 1 J (ggs g w))).card := by
  apply Finset.card_nbij' (fun z => z ∘ finSumFinEquiv.symm) (fun z => z ∘ finSumFinEquiv)
  · intro z hz
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hz ⊢
    obtain ⟨hzb, hzL⟩ := hz
    refine ⟨?_, ?_⟩
    · rw [mem_box_iff] at hzb ⊢
      intro t; exact hzb _
    · unfold LMd preLattice at *
      rw [AddSubgroup.mem_comap] at hzL ⊢
      unfold evalHom at hzL ⊢
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul] at hzL ⊢
      have : ∑ t : Fin (d + b), (z ∘ finSumFinEquiv.symm) t • ggs g w t =
          ∑ i : Fin d ⊕ Fin b, z i • Sum.elim g w i := by
        rw [← Equiv.sum_comp finSumFinEquiv]
        refine Fintype.sum_congr _ _ fun i => ?_
        simp only [Function.comp_apply, Equiv.symm_apply_apply, ggs]
      rw [this]; exact hzL
  · intro z hz
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hz ⊢
    obtain ⟨hzb, hzL⟩ := hz
    refine ⟨?_, ?_⟩
    · rw [mem_box_iff] at hzb ⊢
      intro t; exact hzb _
    · unfold LMd preLattice at *
      rw [AddSubgroup.mem_comap] at hzL ⊢
      unfold evalHom at hzL ⊢
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul] at hzL ⊢
      have : ∑ t : Fin (d + b), z t • ggs g w t =
          ∑ i : Fin d ⊕ Fin b, (z ∘ finSumFinEquiv) i • Sum.elim g w i := by
        rw [← Equiv.sum_comp finSumFinEquiv]
        refine Fintype.sum_congr _ _ fun i => ?_
        simp only [Function.comp_apply, ggs, Equiv.symm_apply_apply]
      rw [← this]; exact hzL
  · intro z _; funext i; simp
  · intro z _; funext t; simp

lemma cV_ge_A {d : ℕ} (gg : Fin d → A) :
    1 / (Fintype.card A : ℝ) ≤ ((Nat.card (Kprime 1 J) : ℝ) /
        (Nat.card (SM 1 gg ⊔ Kprime 1 J : AddSubgroup A))) := by
  have h1 : (1 : ℝ) ≤ Nat.card (Kprime 1 J) := by
    exact_mod_cast Nat.card_pos
  have h2 : (Nat.card (SM 1 gg ⊔ Kprime 1 J : AddSubgroup A) : ℝ) ≤ Fintype.card A := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast Finite.card_subtype_le _
  have h3 : (0 : ℝ) < Nat.card (SM 1 gg ⊔ Kprime 1 J : AddSubgroup A) := by
    exact_mod_cast Nat.card_pos
  have hc : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ hc h3]
  nlinarith

end ambient

end T47

namespace T47

open C48

section ambient2

open Classical in
/-- the per-scale estimate `|N − V| ≤ (1.145/m) V` on the good event -/
lemma scale_bound_A {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] (J : AddSubgroup A)
    (d b : ℕ) (hm : 10 ≤ d + b) (g' : Fin d → A) (w' : Fin b → A) (h : ℕ)
    (hh : ((d + b : ℕ) : ℝ) * Real.exp (31 * ((d + b : ℕ) : ℝ)) ≤ h)
    (hg : ‖Eh 1 (J) (ggs g' w') h‖ ≤
      (2 * h + 1) ^ (d + b) / (((d + b : ℕ) : ℝ) * Fintype.card A)) :
    |(((box (Fin d ⊕ Fin b) h).filter
        (fun z => z ∈ preLattice J (Sum.elim g' w'))).card : ℝ) -
      ((Nat.card (Kprime 1 (J)) : ℝ) /
        (Nat.card (SM 1 (ggs g' w') ⊔ Kprime 1 (J) : AddSubgroup A))) *
          (2 * h + 1) ^ (d + b)| ≤
      1.145 / ((d + b : ℕ) : ℝ) * (((Nat.card (Kprime 1 (J)) : ℝ) /
        (Nat.card (SM 1 (ggs g' w') ⊔ Kprime 1 (J) : AddSubgroup A))) *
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
  obtain ⟨hcount, -, heps⟩ := lemma_4_14 A J (d + b) 1 h (by omega) le_rfl hh1 (ggs g' w')
  have heps' := heps (by omega) (by
    have : Real.exp (31 * m) ≤ m * Real.exp (31 * m) := by nlinarith
    rw [hmdef] at this hh; push_cast at this hh ⊢; linarith)
  rw [← count_transfer_A J g' w' h] at hcount
  set cV := ((Nat.card (Kprime 1 (J)) : ℝ) /
    (Nat.card (SM 1 (ggs g' w') ⊔ Kprime 1 (J) : AddSubgroup A))) with hcV
  have hcV1 := cV_ge_A J (ggs g' w')
  rw [← hcV] at hcV1
  have hcard : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hcV0 : 0 < cV := lt_of_lt_of_le (by positivity) hcV1
  set V := cV * (2 * h + 1) ^ (d + b) with hV
  have hVeq : Vh 1 J (ggs g' w') h = V := by unfold Vh; rw [hV, hcV]; ring
  rw [hVeq] at hcount
  set N := (((box (Fin d ⊕ Fin b) h).filter
        (fun z => z ∈ preLattice J (Sum.elim g' w'))).card : ℝ)
    with hN
  have hNc : ((N : ℝ) : ℂ) = (V : ℂ) * (1 + epsh 1 (J) (ggs g' w') h) +
      Eh 1 (J) (ggs g' w') h := by
    rw [hN]; push_cast; exact hcount
  have hdiff : ((N - V : ℝ) : ℂ) = (V : ℂ) * epsh 1 (J) (ggs g' w') h +
      Eh 1 (J) (ggs g' w') h := by
    push_cast; rw [hNc]; ring
  have hV0 : 0 ≤ V := by positivity
  have habs : |N - V| ≤ V * ‖epsh 1 (J) (ggs g' w') h‖ +
      ‖Eh 1 (J) (ggs g' w') h‖ := by
    have : ‖((N - V : ℝ) : ℂ)‖ = |N - V| := Complex.norm_real _
    rw [← this, hdiff]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hV0]
  rw [← hmdef] at heps'
  have h1 : V * ‖epsh 1 (J) (ggs g' w') h‖ ≤ V * (0.145 / m) := by
    apply mul_le_mul_of_nonneg_left _ hV0
    refine le_trans heps' ?_
    rw [div_le_div_iff₀ hhpos (by positivity)]
    have := mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 0.145)
    nlinarith
  have h2 : ‖Eh 1 (J) (ggs g' w') h‖ ≤ V / m := by
    refine le_trans hg ?_
    rw [hV, div_le_div_iff₀ (by positivity) (by positivity)]
    have hp : (0 : ℝ) ≤ (2 * h + 1) ^ (d + b) := by positivity
    have : (2 * (h : ℝ) + 1) ^ (d + b) * m ≤ cV * (2 * h + 1) ^ (d + b) * (m * Fintype.card A) := by
      have h3 : 1 ≤ cV * Fintype.card A := by
        have h4 := hcV1
        rw [div_le_iff₀ hcard] at h4; linarith
      have hpm : (0 : ℝ) ≤ (2 * h + 1) ^ (d + b) * m := by positivity
      nlinarith
    linarith
  calc |N - V| ≤ V * (0.145 / m) + V / m := by linarith
    _ = 1.145 / m * V := by ring


open Classical in
/-- on the good event at both scales the lattice has a short basis -/
lemma good_imp_short_A {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] (J : AddSubgroup A)
    (d b : ℕ) (hm : 10 ≤ d + b) (g' : Fin d → A) (w' : Fin b → A)
    (hg0 : ‖Eh 1 (J) (ggs g' w') ((d + b) * ⌈Real.exp (31 * ((d + b : ℕ) : ℝ))⌉₊)‖ ≤
      (2 * (((d + b) * ⌈Real.exp (31 * ((d + b : ℕ) : ℝ))⌉₊ : ℕ) : ℝ) + 1) ^ (d + b) /
        (((d + b : ℕ) : ℝ) * Fintype.card A))
    (hg1 : ‖Eh 1 (J) (ggs g' w')
        ((8 * (d + b) * 2 ^ (d + b)) * ((d + b) * ⌈Real.exp (31 * ((d + b : ℕ) : ℝ))⌉₊))‖ ≤
      (2 * (((8 * (d + b) * 2 ^ (d + b)) * ((d + b) * ⌈Real.exp (31 * ((d + b : ℕ) : ℝ))⌉₊) : ℕ) : ℝ)
        + 1) ^ (d + b) / (((d + b : ℕ) : ℝ) * Fintype.card A)) :
    HasShortBasis (preLattice J (Sum.elim g' w'))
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
  have sb0 := scale_bound_A J d b hm g' w' h0 hh0r hg0
  have sb1 := scale_bound_A J d b hm g' w' (k * h0) hh1r hg1
  set Λ := preLattice J (Sum.elim g' w') with hΛ
  set cV := ((Nat.card (Kprime 1 (J)) : ℝ) /
    (Nat.card (SM 1 (ggs g' w') ⊔ Kprime 1 (J) : AddSubgroup A))) with hcV
  have hcV1 := cV_ge_A J (ggs g' w')
  rw [← hcV] at hcV1
  have hcard : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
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


end ambient2

end T47

namespace T47

open C48

section Esub

variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]

lemma fchi_eq (χ : AddChar A ℂ) (h : ℕ) : C48.fchi χ h = P416.fchi χ h := rfl

/-- `Σ_{y ∈ 𝒳} |f_χ(y)| ≤ X √18 h e^{−5d}` on a good subset -/
lemma sum_norm_fchi_good (𝒳 : Finset A) (X : ℕ) (hX : 𝒳.card = X) (d : ℕ)
    (hgood : ∀ ψ : AddChar A ℂ, ψ ≠ 1 → ‖∑ x ∈ 𝒳, ψ x‖ ≤ X * Real.exp (-(10 * (d : ℝ))))
    (χ : AddChar A ℂ) (h : ℕ) (hh1 : 1 ≤ h) (hord : Real.exp (10 * (d : ℝ)) ≤ orderOf χ)
    (hh : Real.exp (10 * (d : ℝ)) ≤ h) :
    ∑ y ∈ 𝒳, ‖C48.fchi χ h y‖ ≤ X * (Real.sqrt 18 * h * Real.exp (-(5 * (d : ℝ)))) := by
  set δ := Real.exp (-(10 * (d : ℝ))) with hδdef
  have hδ : 0 < δ := Real.exp_pos _
  have hδinv : 1 / δ = Real.exp (10 * (d : ℝ)) := by rw [hδdef, Real.exp_neg, one_div, inv_inv]
  have hS := P416.sum_normSq_on_good 𝒳 X hX δ hδ.le hgood χ h
  have hn := P416.good_numeric h hh1 δ hδ (orderOf χ) (by rw [hδinv]; exact hord) (by rw [hδinv]; exact hh)
  have hS' : ∑ y ∈ 𝒳, ‖C48.fchi χ h y‖ ^ 2 ≤ X * (18 * h ^ 2 * δ) := by
    rw [fchi_eq]
    exact le_trans hS (mul_le_mul_of_nonneg_left hn (by positivity))
  have hcs := sq_sum_le_card_mul_sum_sq (s := 𝒳) (f := fun y => ‖C48.fchi χ h y‖)
  rw [hX] at hcs
  have hy : (Real.sqrt 18 * h * Real.exp (-(5 * (d : ℝ)))) ^ 2 = 18 * h ^ 2 * δ := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), hδdef, ← Real.exp_nat_mul]; ring_nf
  have h4 : (∑ y ∈ 𝒳, ‖C48.fchi χ h y‖) ^ 2 ≤ ((X : ℝ) * (Real.sqrt 18 * h * Real.exp (-(5 * (d : ℝ))))) ^ 2 := by
    calc (∑ y ∈ 𝒳, ‖C48.fchi χ h y‖) ^ 2 ≤ X * ∑ y ∈ 𝒳, ‖C48.fchi χ h y‖ ^ 2 := by exact_mod_cast hcs
      _ ≤ X * (X * (18 * h ^ 2 * δ)) := mul_le_mul_of_nonneg_left hS' (by positivity)
      _ = ((X : ℝ) * (Real.sqrt 18 * h * Real.exp (-(5 * (d : ℝ))))) ^ 2 := by rw [mul_pow, hy]; ring
  exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
    two_ne_zero).mp h4

open Classical in
/-- `Σ_{g ∈ 𝒳^d} |E(h)| ≤ X^d (2h+1)^b (√18 h e^{−5d})^d` on a good subset -/
lemma Eh_subset_bound (J : AddSubgroup A) {d b : ℕ} (w : Fin b → A) (𝒳 : Finset A) (X : ℕ)
    (hX : 𝒳.card = X)
    (hgood : ∀ ψ : AddChar A ℂ, ψ ≠ 1 → ‖∑ x ∈ 𝒳, ψ x‖ ≤ X * Real.exp (-(10 * (d : ℝ))))
    (h : ℕ) (hh : Real.exp (31 * ((d + b : ℕ) : ℝ)) ≤ h) :
    ∑ g ∈ Fintype.piFinset (fun _ : Fin d => 𝒳), ‖Eh 1 J (ggs g w) h‖ ≤
      (X : ℝ) ^ d * ((2 * h + 1) ^ b * (Real.sqrt 18 * h * Real.exp (-(5 * (d : ℝ)))) ^ d) := by
  haveI : Fintype (AddChar A ℂ) := Fintype.ofFinite _
  set m : ℝ := ((d + b : ℕ) : ℝ) with hm
  have hdm : (d : ℝ) ≤ m := by
    rw [hm]; push_cast; linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hh1 : 1 ≤ h := by
    have : (1 : ℝ) ≤ Real.exp (31 * m) := Real.one_le_exp (by positivity)
    exact_mod_cast le_trans this hh
  have hhd : Real.exp (10 * (d : ℝ)) ≤ h :=
    le_trans (Real.exp_le_exp.mpr (by linarith)) hh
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
  set Q : ℝ := Real.sqrt 18 * h * Real.exp (-(5 * (d : ℝ))) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hpt : ∀ g : Fin d → A, ‖Eh 1 J (ggs g w) h‖ ≤
      (1 / (nA : ℝ)) * ∑ χ ∈ B, (∏ i, ‖C48.fchi χ h (g i)‖) * (2 * h + 1) ^ b := by
    intro g
    unfold Eh
    rw [norm_mul, ← hnA]
    have hn1 : ‖(1 / (nA : ℂ))‖ = 1 / (nA : ℝ) := by
      rw [norm_div, norm_one, Complex.norm_natCast]
    rw [hn1]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
    refine le_trans (norm_sum_le _ _) ?_
    have hsub : (Set.toFinite (charAplus (G := A) 1 J (ggs g w))).toFinset ⊆ B := by
      intro χ hχ
      rw [Set.Finite.mem_toFinset] at hχ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ.1, by simpa [hm] using hχ.2.2⟩
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _) ?_
    refine Finset.sum_le_sum fun χ _ => ?_
    rw [Fchi_ggs, norm_mul, norm_prod, norm_prod]
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    calc ∏ j, ‖C48.fchi χ h (w j)‖ ≤ ∏ _j : Fin b, ((2 * h + 1 : ℝ)) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => norm_fchi_le χ h (w j))
      _ = (2 * h + 1) ^ b := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc ∑ g ∈ Fintype.piFinset (fun _ : Fin d => 𝒳), ‖Eh 1 J (ggs g w) h‖
      ≤ ∑ g ∈ Fintype.piFinset (fun _ : Fin d => 𝒳),
          (1 / (nA : ℝ)) * ∑ χ ∈ B, (∏ i, ‖C48.fchi χ h (g i)‖) * (2 * h + 1) ^ b :=
        Finset.sum_le_sum fun g _ => hpt g
    _ = (1 / (nA : ℝ)) * ∑ χ ∈ B, (∏ _i : Fin d, ∑ y ∈ 𝒳, ‖C48.fchi χ h y‖) * (2 * h + 1) ^ b := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [← Finset.sum_mul, Finset.prod_univ_sum]
    _ ≤ (1 / (nA : ℝ)) * ∑ _χ ∈ B, ((X : ℝ) * Q) ^ d * (2 * h + 1) ^ b := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine Finset.sum_le_sum fun χ hχ => ?_
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        apply pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        have hχ' := (Finset.mem_filter.mp hχ).2.2
        have hord : Real.exp (10 * (d : ℝ)) ≤ orderOf χ :=
          le_trans (Real.exp_le_exp.mpr (by linarith)) hχ'.le
        exact sum_norm_fchi_good 𝒳 X hX d hgood χ h hh1 hord hhd
    _ ≤ (X : ℝ) ^ d * ((2 * h + 1) ^ b * Q ^ d) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hY : 0 ≤ ((X : ℝ) * Q) ^ d * (2 * h + 1) ^ b := by positivity
        calc 1 / (nA : ℝ) * (B.card * (((X : ℝ) * Q) ^ d * (2 * h + 1) ^ b))
            ≤ 1 / (nA : ℝ) * (nA * (((X : ℝ) * Q) ^ d * (2 * h + 1) ^ b)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBle hY) (by positivity)
          _ = (X : ℝ) ^ d * ((2 * h + 1) ^ b * Q ^ d) := by
              rw [mul_pow]
              field_simp

end Esub

end T47

namespace T47

open C48

section fail

lemma markov_num2 (d b : ℕ) (hb : b ≤ d) (hd6 : 7 ≤ d) (cardA : ℝ) (hc0 : 0 ≤ cardA)
    (hc : cardA ≤ (2 : ℝ) ^ (d ^ 2)) :
    ((d + b : ℕ) : ℝ) * cardA * (Real.sqrt 18 * Real.exp (-(5 * (d : ℝ))) / 2) ^ d ≤
      Real.exp (-4 * (d : ℝ) ^ 2) := by
  have hdr : (7 : ℝ) ≤ d := by exact_mod_cast hd6
  have hm : ((d + b : ℕ) : ℝ) ≤ 2 * d := by
    push_cast; have : (b : ℝ) ≤ d := by exact_mod_cast hb
    linarith
  have h2d : 2 * (d : ℝ) ≤ Real.exp d := by
    have := Real.quadratic_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ d)
    nlinarith
  have h2 : (2 : ℝ) ^ (d ^ 2) ≤ Real.exp (0.7 * (d : ℝ) ^ 2) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have := Real.log_two_lt_d9
    push_cast
    have : (0 : ℝ) ≤ (d : ℝ) ^ 2 := by positivity
    nlinarith
  have h18 : Real.sqrt 18 / 2 ≤ Real.exp 0.85 := by
    have hs : Real.sqrt 18 ≤ 4.25 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have he : (2.125 : ℝ) ≤ Real.exp 0.85 := by
      have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.85)
      norm_num at this ⊢; linarith
    linarith
  have hq : (Real.sqrt 18 * Real.exp (-(5 * (d : ℝ))) / 2) ^ d ≤
      Real.exp (0.85 * d) * Real.exp (-(5 * (d : ℝ) ^ 2)) := by
    have e1 : Real.sqrt 18 * Real.exp (-(5 * (d : ℝ))) / 2 = (Real.sqrt 18 / 2) * Real.exp (-(5 * (d : ℝ))) := by ring
    rw [e1, mul_pow]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · calc (Real.sqrt 18 / 2) ^ d ≤ Real.exp 0.85 ^ d := pow_le_pow_left₀ (by positivity) h18 d
        _ = Real.exp (0.85 * d) := by rw [← Real.exp_nat_mul]; ring_nf
    · rw [← Real.exp_nat_mul]; apply le_of_eq; congr 1; ring
  calc ((d + b : ℕ) : ℝ) * cardA * (Real.sqrt 18 * Real.exp (-(5 * (d : ℝ))) / 2) ^ d
      ≤ Real.exp d * Real.exp (0.7 * (d : ℝ) ^ 2) * (Real.exp (0.85 * d) * Real.exp (-(5 * (d : ℝ) ^ 2))) := by
        apply mul_le_mul (mul_le_mul (le_trans hm h2d) (le_trans hc h2) hc0 (by positivity)) hq
          (by positivity) (by positivity)
    _ = Real.exp (d + 0.7 * (d : ℝ) ^ 2 + 0.85 * d - 5 * (d : ℝ) ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-4 * (d : ℝ) ^ 2) := by
        apply Real.exp_le_exp.mpr; nlinarith

variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]

open Classical in
/-- on a good subset, the conditional failure count is at most `2 e^{−4d²} X^d` -/
lemma good_subset_fail (J : AddSubgroup A) (d b : ℕ) (hm : 10 ≤ d + b) (hbd : b ≤ d) (hd6 : 7 ≤ d)
    (w : Fin b → A) (𝒳 : Finset A) (X : ℕ) (hX : 𝒳.card = X)
    (hgood : ∀ ψ : AddChar A ℂ, ψ ≠ 1 → ‖∑ x ∈ 𝒳, ψ x‖ ≤ X * Real.exp (-(10 * (d : ℝ))))
    (hNd : (Fintype.card A : ℝ) ≤ (2 : ℝ) ^ (d ^ 2)) :
    (((Fintype.piFinset (fun _ : Fin d => 𝒳)).filter (fun g =>
        ¬ HasShortBasis (preLattice J (Sum.elim g w)) (Real.exp (33 * ((d + b : ℕ) : ℝ))))).card : ℝ) ≤
      2 * Real.exp (-4 * (d : ℝ) ^ 2) * (X : ℝ) ^ d := by
  set m := d + b with hmdef
  set h0 : ℕ := m * ⌈Real.exp (31 * (m : ℝ))⌉₊ with hh0
  set h1 : ℕ := (8 * m * 2 ^ m) * (m * ⌈Real.exp (31 * (m : ℝ))⌉₊) with hh1
  set thr : ℕ → ℝ := fun h => (2 * (h : ℝ) + 1) ^ m / ((m : ℝ) * Fintype.card A) with hthr
  set bad : ℕ → Finset (Fin d → A) := fun h => (Fintype.piFinset (fun _ : Fin d => 𝒳)).filter
    (fun g => thr h < ‖Eh 1 J (ggs g w) h‖) with hbad
  have hcardpos : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hmr : (10 : ℝ) ≤ m := by exact_mod_cast hm
  -- Markov at a scale `h ≥ e^{31m}`
  have hbadb : ∀ h : ℕ, Real.exp (31 * (m : ℝ)) ≤ h →
      ((bad h).card : ℝ) ≤ Real.exp (-4 * (d : ℝ) ^ 2) * (X : ℝ) ^ d := by
    intro h hh
    have hsum := Eh_subset_bound J w 𝒳 X hX hgood h hh
    have hthr0 : 0 < thr h := by simp only [hthr]; positivity
    have hmk : ((bad h).card : ℝ) * thr h ≤
        ∑ g ∈ Fintype.piFinset (fun _ : Fin d => 𝒳), ‖Eh 1 J (ggs g w) h‖ := by
      calc ((bad h).card : ℝ) * thr h = ∑ _g ∈ bad h, thr h := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ g ∈ bad h, ‖Eh 1 J (ggs g w) h‖ :=
            Finset.sum_le_sum fun g hg => (Finset.mem_filter.mp hg).2.le
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => norm_nonneg _)
    have hh1' : (1 : ℝ) ≤ h := le_trans (Real.one_le_exp (by positivity)) hh
    have h2h : (h : ℝ) / (2 * h + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hnum := markov_num2 d b hbd hd6 (Fintype.card A) hcardpos.le hNd
    set Q := Real.sqrt 18 * h * Real.exp (-(5 * (d : ℝ))) with hQ
    -- `(2h+1)^b Q^d ≤ m |A| (√18 e^{−5d}/2)^d · thr h`
    have hkey : (2 * (h : ℝ) + 1) ^ b * Q ^ d ≤
        ((m : ℝ) * Fintype.card A * (Real.sqrt 18 * Real.exp (-(5 * (d : ℝ))) / 2) ^ d) * thr h := by
      simp only [hthr]
      rw [hmdef, pow_add]
      have hm0 : (0 : ℝ) < ((d + b : ℕ) : ℝ) := by positivity
      have hQd : Q ^ d ≤ (2 * (h : ℝ) + 1) ^ d * (Real.sqrt 18 * Real.exp (-(5 * (d : ℝ))) / 2) ^ d := by
        rw [← mul_pow]
        apply pow_le_pow_left₀ (by positivity)
        rw [hQ]
        have : (h : ℝ) ≤ (2 * h + 1) / 2 := by linarith
        have hp : 0 ≤ Real.sqrt 18 * Real.exp (-(5 * (d : ℝ))) := by positivity
        nlinarith
      have e : ((d + b : ℕ) : ℝ) * Fintype.card A * (Real.sqrt 18 * Real.exp (-(5 * (d : ℝ))) / 2) ^ d *
          ((2 * (h : ℝ) + 1) ^ d * (2 * h + 1) ^ b / (((d + b : ℕ) : ℝ) * Fintype.card A)) =
          (2 * (h : ℝ) + 1) ^ b * ((2 * h + 1) ^ d * (Real.sqrt 18 * Real.exp (-(5 * (d : ℝ))) / 2) ^ d) := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left hQd (by positivity)
    have : ((bad h).card : ℝ) * thr h ≤ (Real.exp (-4 * (d : ℝ) ^ 2) * (X : ℝ) ^ d) * thr h := by
      calc ((bad h).card : ℝ) * thr h ≤ _ := hmk
        _ ≤ (X : ℝ) ^ d * ((2 * h + 1) ^ b * Q ^ d) := hsum
        _ ≤ (X : ℝ) ^ d * (((m : ℝ) * Fintype.card A * (Real.sqrt 18 * Real.exp (-(5 * (d : ℝ))) / 2) ^ d) * thr h) :=
            mul_le_mul_of_nonneg_left hkey (by positivity)
        _ ≤ (X : ℝ) ^ d * (Real.exp (-4 * (d : ℝ) ^ 2) * thr h) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_right hnum hthr0.le
        _ = (Real.exp (-4 * (d : ℝ) ^ 2) * (X : ℝ) ^ d) * thr h := by ring
    exact le_of_mul_le_mul_right this hthr0
  have hh0r : Real.exp (31 * (m : ℝ)) ≤ (h0 : ℝ) := by
    simp only [hh0]; push_cast
    have h1' : Real.exp (31 * (m : ℝ)) ≤ (⌈Real.exp (31 * (m : ℝ))⌉₊ : ℝ) := Nat.le_ceil _
    have h2' : (1 : ℝ) ≤ m := by linarith
    nlinarith [Real.exp_pos (31 * (m : ℝ))]
  have hh1r : Real.exp (31 * (m : ℝ)) ≤ (h1 : ℝ) := by
    have hk : (1 : ℝ) ≤ ((8 * m * 2 ^ m : ℕ) : ℝ) := by
      have : 1 ≤ 8 * m * 2 ^ m := by
        have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        nlinarith
      exact_mod_cast this
    have : (h1 : ℝ) = ((8 * m * 2 ^ m : ℕ) : ℝ) * (h0 : ℝ) := by
      simp only [hh1, hh0]; push_cast; ring
    rw [this]
    have : (0 : ℝ) ≤ h0 := by positivity
    nlinarith
  have hb0 := hbadb h0 hh0r
  have hb1 := hbadb h1 hh1r
  have hsub : (Fintype.piFinset (fun _ : Fin d => 𝒳)).filter (fun g =>
      ¬ HasShortBasis (preLattice J (Sum.elim g w)) (Real.exp (33 * ((d + b : ℕ) : ℝ)))) ⊆
      bad h0 ∪ bad h1 := by
    intro g hg
    obtain ⟨hgX, hgnot⟩ := Finset.mem_filter.mp hg
    by_contra hcon
    rw [Finset.mem_union, not_or] at hcon
    obtain ⟨n0, n1⟩ := hcon
    have e0 : ‖Eh 1 J (ggs g w) h0‖ ≤ thr h0 := by
      by_contra h'; push_neg at h'; exact n0 (Finset.mem_filter.mpr ⟨hgX, h'⟩)
    have e1 : ‖Eh 1 J (ggs g w) h1‖ ≤ thr h1 := by
      by_contra h'; push_neg at h'; exact n1 (Finset.mem_filter.mpr ⟨hgX, h'⟩)
    exact hgnot (good_imp_short_A J d b hm g w e0 e1)
  have hc := Finset.card_le_card hsub
  have hu := Finset.card_union_le (bad h0) (bad h1)
  have : (((Fintype.piFinset (fun _ : Fin d => 𝒳)).filter (fun g =>
      ¬ HasShortBasis (preLattice J (Sum.elim g w)) (Real.exp (33 * ((d + b : ℕ) : ℝ))))).card : ℝ) ≤
      (bad h0).card + (bad h1).card := by exact_mod_cast le_trans hc hu
  linarith

end fail

end T47

namespace T47

section final

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

open Classical in
lemma probSS_ge (X d : ℕ) (hXN : X ≤ Fintype.card G) (hX0 : 0 < X) (P : (Fin d → G) → Prop)
    (Bad : Finset G → Prop) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ 𝒳 ∈ subsetsOfSize G X, ¬ Bad 𝒳 →
      (((Fintype.piFinset (fun _ : Fin d => 𝒳)).filter (fun g => ¬ P g)).card : ℝ) ≤ ε * (X : ℝ) ^ d) :
    1 - probSubset X Bad - ε ≤ probSubsetSample X d P := by
  unfold probSubsetSample probSubset
  set S := subsetsOfSize G X with hS
  have hpos : (0 : ℝ) < S.card := by
    rw [hS]; unfold subsetsOfSize
    rw [Finset.card_powersetCard, Finset.card_univ]
    exact_mod_cast Nat.choose_pos hXN
  have hXd : (0 : ℝ) < (X : ℝ) ^ d := by positivity
  have hratio : ∀ 𝒳 ∈ S, (1 - ε) - (if Bad 𝒳 then 1 else 0) ≤
      (((Fintype.piFinset (fun _ : Fin d => 𝒳)).filter P).card : ℝ) / ((𝒳.card : ℝ) ^ d) := by
    intro 𝒳 h𝒳
    have hcard : 𝒳.card = X := by
      have := h𝒳; rw [hS] at this; unfold subsetsOfSize at this
      rw [Finset.mem_powersetCard] at this; exact this.2
    rw [hcard]
    have htot : (((Fintype.piFinset (fun _ : Fin d => 𝒳)).filter P).card : ℝ) +
        (((Fintype.piFinset (fun _ : Fin d => 𝒳)).filter (fun g => ¬ P g)).card : ℝ) = (X : ℝ) ^ d := by
      have := Finset.card_filter_add_card_filter_not (s := Fintype.piFinset (fun _ : Fin d => 𝒳)) P
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcard] at this
      exact_mod_cast this
    rw [le_div_iff₀ hXd]
    split_ifs with hb
    · have : (0 : ℝ) ≤ (((Fintype.piFinset (fun _ : Fin d => 𝒳)).filter P).card : ℝ) := by positivity
      nlinarith
    · have := hε 𝒳 h𝒳 hb
      nlinarith
  have hsum : ∑ 𝒳 ∈ S, ((1 - ε) - (if Bad 𝒳 then (1 : ℝ) else 0)) ≤
      ∑ 𝒳 ∈ S, (((Fintype.piFinset (fun _ : Fin d => 𝒳)).filter P).card : ℝ) / ((𝒳.card : ℝ) ^ d) :=
    Finset.sum_le_sum hratio
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_boole] at hsum
  have hL : 1 - ((S.filter Bad).card : ℝ) / S.card - ε =
      (1 / (S.card : ℝ)) * ((S.card : ℝ) * (1 - ε) - ((S.filter Bad).card : ℝ)) := by
    field_simp; ring
  rw [hL]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  convert hsum using 2

/-- `N^{−15} ≤ e^{−4d²}` -/
lemma N15_le (n : ℕ) (c : ℝ) (hc : 0 < c) (N : ℕ) (hNlow : (2 : ℝ) ^ n < 2 * N)
    (hn1 : (6000 : ℝ) ^ 4 ≤ n) (hn2 : (14.5 * c + 5) ^ 4 ≤ (n : ℝ)) :
    (N : ℝ) ^ (-15 : ℤ) ≤ Real.exp (-4 * (dParam n c : ℝ) ^ 2) := by
  have hn0 : (0 : ℝ) < n := by linarith [show (0 : ℝ) < 6000 ^ 4 by norm_num]
  have hN0 : (0 : ℝ) < N := by
    have : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    linarith
  set q := Real.sqrt (Real.sqrt n) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hq4 : q ^ 4 = n := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hq2, Real.sq_sqrt hn0.le]
  have hqc : 14.5 * c + 5 ≤ q := by
    by_contra h; push_neg at h
    have : q ^ 4 < (14.5 * c + 5) ^ 4 := pow_lt_pow_left₀ h hq0 (by norm_num)
    linarith
  have hL := P416.log_le_four_qroot n hn0
  rw [← hq] at hL
  have hl2 : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlog2 : log2 n ≤ 1.45 * Real.log n := by
    unfold log2
    rw [Real.logb, div_le_iff₀ (by linarith)]
    have : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    nlinarith
  have hlog2nn : 0 ≤ c * log2 n := by
    apply mul_nonneg hc.le
    unfold log2; exact Real.logb_nonneg (by norm_num) (by linarith)
  have hd : (dParam n c : ℝ) ≤ q ^ 2 + 2 + 1.45 * c * Real.log n := by
    unfold dParam
    push_cast
    have h1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg (n : ℝ))
    have h2 := Nat.ceil_lt_add_one hlog2nn
    rw [hq2]
    nlinarith
  have hd0 : (0 : ℝ) ≤ dParam n c := Nat.cast_nonneg _
  -- `d ≤ 1.4 q²`
  have hd2 : (dParam n c : ℝ) ≤ 1.4 * q ^ 2 := by
    have h1 : 1.45 * c * Real.log n ≤ 5.8 * c * q := by nlinarith
    have h2 : 2 + 5.8 * c * q ≤ 0.4 * q ^ 2 := by nlinarith
    linarith
  have hdsq : (dParam n c : ℝ) ^ 2 ≤ 1.96 * n := by
    rw [← hq4]
    have := pow_le_pow_left₀ hd0 hd2 2
    nlinarith
  -- `15 ln N ≥ 4 d²`
  have hn1' : (1 : ℝ) ≤ n := by linarith [show (1 : ℝ) ≤ 6000 ^ 4 by norm_num]
  have hn1n : 1 ≤ n := by exact_mod_cast hn1'
  have hlnN : ((n : ℝ) - 1) * Real.log 2 < Real.log N := by
    have h1 : (2 : ℝ) ^ (n - 1) < N := by
      have e : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [e] at hNlow; linarith
    have h2 := Real.log_lt_log (by positivity) h1
    rw [Real.log_pow, Nat.cast_sub hn1n] at h2
    push_cast at h2
    exact h2
  have hN15 : (N : ℝ) ^ (-15 : ℤ) = Real.exp (-(15 * Real.log N)) := by
    rw [zpow_neg, zpow_ofNat, Real.exp_neg, ← Real.exp_log hN0, ← Real.exp_nat_mul,
      Real.exp_log hN0]
    push_cast; ring_nf
  rw [hN15]
  apply Real.exp_le_exp.mpr
  nlinarith

end final

end T47

open T47 in
theorem solution : ∃ C : ℝ, ∀ c : ℝ, 0 < c → ∃ n₀ : ℕ,
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
    n₀ ≤ Nat.clog 2 (Fintype.card G) → ∀ (K : AddSubgroup G) (b : ℕ),
    b ≤ dParam (Nat.clog 2 (Fintype.card G)) c → ∀ w : Fin b → G,
    1 - C * Real.exp (-4 * (dParam (Nat.clog 2 (Fintype.card G)) c : ℝ) ^ 2) ≤
      probSubsetSample (Xparam (Nat.clog 2 (Fintype.card G))) (dParam (Nat.clog 2 (Fintype.card G)) c)
        (fun g => HasShortBasis (preLattice K (Sum.elim g w))
          (Real.exp (33 * ((dParam (Nat.clog 2 (Fintype.card G)) c + b : ℕ) : ℝ)))) := by
  refine ⟨3, fun c hc => ⟨⌈(6000 : ℝ) ^ 4 + (45 + 29 * c) ^ 2 + (14.5 * c + 5) ^ 4⌉₊ + 3, ?_⟩⟩
  intro G _ _ _ hn0 K b hb w
  classical
  set N := Fintype.card G with hNdef
  set n := Nat.clog 2 N with hndef
  set d := dParam n c with hddef
  set X := Xparam n with hXdef
  -- sizes
  have hnr : (6000 : ℝ) ^ 4 + (45 + 29 * c) ^ 2 + (14.5 * c + 5) ^ 4 ≤ n := by
    have h1 := Nat.le_ceil ((6000 : ℝ) ^ 4 + (45 + 29 * c) ^ 2 + (14.5 * c + 5) ^ 4)
    have h2 : ((⌈(6000 : ℝ) ^ 4 + (45 + 29 * c) ^ 2 + (14.5 * c + 5) ^ 4⌉₊ : ℕ) : ℝ) ≤ n := by
      exact_mod_cast le_trans (Nat.le_add_right _ _) hn0
    linarith
  have hq0' : (0 : ℝ) ≤ (14.5 * c + 5) ^ 4 := by positivity
  have hn2 : (14.5 * c + 5) ^ 4 ≤ (n : ℝ) := by
    have : (0 : ℝ) ≤ (45 + 29 * c) ^ 2 := sq_nonneg _
    have : (0 : ℝ) ≤ 6000 ^ 4 := by norm_num
    linarith
  have hsq0 : (0 : ℝ) ≤ (45 + 29 * c) ^ 2 := sq_nonneg _
  have h6000 : (0 : ℝ) ≤ 6000 ^ 4 := by norm_num
  have hn6000 : (6000 : ℝ) ^ 4 ≤ n := by linarith
  have hnc : (45 + 29 * c) ^ 2 ≤ (n : ℝ) := by linarith
  have hn10 : 10 ≤ n := by
    have : (10 : ℝ) ≤ n := le_trans (by norm_num) hn6000
    exact_mod_cast this
  have hn3 : 3 ≤ n := by omega
  have hn0r : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN2 : N ≤ 2 ^ n := Nat.le_pow_clog one_lt_two N
  have hN1 : 1 < N := by
    by_contra h
    push_neg at h
    have : n = 0 := by rw [hndef]; exact Nat.clog_of_right_le_one h 2
    omega
  have hNlow : 2 ^ (n - 1) < N := Nat.pow_pred_clog_lt_self one_lt_two hN1
  have hN2r : (N : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hN2
  have hNlowr : (2 : ℝ) ^ n < 2 * N := by
    have e : 2 ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h2 : (2 : ℕ) ^ n < 2 * N := by rw [e]; omega
    exact_mod_cast h2
  -- `d`
  have hsqrtn : Real.sqrt n ≤ d := by
    rw [hddef]; unfold dParam; push_cast
    have h1 := Nat.le_ceil (Real.sqrt (n : ℝ))
    have h2 : (0 : ℝ) ≤ (⌈c * log2 n⌉₊ : ℝ) := Nat.cast_nonneg _
    linarith
  have hsq6000 : (6000 : ℝ) ^ 2 ≤ Real.sqrt n := by
    rw [show (6000 : ℝ) ^ 2 = Real.sqrt ((6000 ^ 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by rw [← pow_mul]; exact hn6000)
  have hd5 : 5 ≤ d := by
    have : (5 : ℝ) ≤ d := le_trans (le_trans (by norm_num) hsq6000) hsqrtn
    exact_mod_cast this
  have hnd : n ≤ d ^ 2 := by
    have : (n : ℝ) ≤ (d : ℝ) ^ 2 := by
      calc (n : ℝ) = Real.sqrt n ^ 2 := (Real.sq_sqrt hn0r.le).symm
        _ ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrtn 2
    exact_mod_cast this
  have hNd : (N : ℝ) ≤ (2 : ℝ) ^ (d ^ 2) :=
    le_trans hN2r (pow_le_pow_right₀ (by norm_num) hnd)
  -- `X`
  set E := Real.exp (500 * Real.sqrt n * Real.log n) with hEdef
  have hpow : (n : ℝ) ^ (500 * Real.sqrt n) = E := by
    rw [hEdef, Real.rpow_def_of_pos hn0r]; ring_nf
  have hE1 : (1 : ℝ) ≤ E := by
    apply Real.one_le_exp
    have : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    positivity
  have hXlow : E ≤ X := by
    rw [← hpow, hXdef]; exact Nat.le_ceil _
  have hXup : (X : ℝ) ≤ 2 * E := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n : ℝ) ^ (500 * Real.sqrt n) by positivity)
    rw [hpow] at h1
    have h2 : (X : ℝ) = (⌈(n : ℝ) ^ (500 * Real.sqrt n)⌉₊ : ℝ) := rfl
    rw [h2, hpow]; linarith
  have hXpos : 0 < X := by
    have : (0 : ℝ) < X := by linarith
    exact_mod_cast this
  have hC : 2 * X ^ 2 ≤ N := by
    have h1 := P416.num_C n hn6000
    have hE2 : Real.exp (1000 * Real.sqrt n * Real.log n) = E ^ 2 := by
      rw [hEdef, ← Real.exp_nat_mul]; ring_nf
    rw [hE2] at h1
    have := P416.X_sq_num X E ((2 : ℝ) ^ n) N hE1 hXup (Nat.cast_nonneg X) h1 hNlowr
    exact_mod_cast this
  have hXN : X ≤ N := by
    have : X ≤ X ^ 2 := by nlinarith
    omega
  -- the bad event and its probability
  set δ := Real.exp (-(10 * (d : ℝ))) with hδdef
  have hδ : 0 < δ := Real.exp_pos _
  set t := X * δ / Real.sqrt 2 with htdef
  have hXr : (0 : ℝ) < X := by exact_mod_cast hXpos
  have ht : 0 < t := by positivity
  have hst : Real.sqrt 2 * t = X * δ := by
    rw [htdef]; field_simp
  have hbad := P416.prob_bad_le X hXpos hC t ht
  have hfail : 8 * (N : ℝ) * Real.exp (-(t ^ 2 / (2 * X))) ≤ (N : ℝ) ^ (-15 : ℤ) := by
    rw [htdef, P416.t2_eq X δ hXr d hδdef]
    have hD := P416.num_D n c hc hnc hn3
    rw [← hddef] at hD
    have h12 := P416.twelve_num n d X (le_trans hD hXlow)
    exact P416.fail_num N n (by omega) hN2r hn10 _ h12
  have hd7 : 7 ≤ d := by
    have : (7 : ℝ) ≤ d := le_trans (le_trans (by norm_num) hsq6000) hsqrtn
    exact_mod_cast this
  have hm10 : 10 ≤ d + b := by
    have : (10 : ℝ) ≤ d := le_trans (le_trans (by norm_num) hsq6000) hsqrtn
    have : 10 ≤ d := by exact_mod_cast this
    omega
  have hN15 := N15_le n c hc N hNlowr hn6000 hn2
  have hε : ∀ 𝒳 ∈ subsetsOfSize G X, ¬ (fun 𝒳 : Finset G => ∃ ψ : AddChar G ℂ, ψ ≠ 1 ∧
      Real.sqrt 2 * t < ‖∑ x ∈ 𝒳, ψ x‖) 𝒳 →
      (((Fintype.piFinset (fun _ : Fin d => 𝒳)).filter (fun g => ¬ (fun g => HasShortBasis
        (preLattice K (Sum.elim g w)) (Real.exp (33 * ((d + b : ℕ) : ℝ)))) g)).card : ℝ) ≤
        (2 * Real.exp (-4 * (d : ℝ) ^ 2)) * (X : ℝ) ^ d := by
    intro 𝒳 h𝒳 hnot
    have hcard : 𝒳.card = X := by
      unfold subsetsOfSize at h𝒳; rw [Finset.mem_powersetCard] at h𝒳; exact h𝒳.2
    have hgood : ∀ ψ : AddChar G ℂ, ψ ≠ 1 → ‖∑ x ∈ 𝒳, ψ x‖ ≤ X * Real.exp (-(10 * (d : ℝ))) := by
      intro ψ hψ
      by_contra hlt
      push_neg at hlt
      exact hnot ⟨ψ, hψ, by rw [hst]; exact hlt⟩
    exact good_subset_fail K d b hm10 hb hd7 w 𝒳 X hcard hgood hNd
  have hfin := probSS_ge X d hXN hXpos _ _ (2 * Real.exp (-4 * (d : ℝ) ^ 2)) (by positivity) hε
  have hb1 : probSubset X (fun 𝒳 : Finset G => ∃ ψ : AddChar G ℂ, ψ ≠ 1 ∧
      Real.sqrt 2 * t < ‖∑ x ∈ 𝒳, ψ x‖) ≤ Real.exp (-4 * (d : ℝ) ^ 2) := by
    linarith
  linarith
