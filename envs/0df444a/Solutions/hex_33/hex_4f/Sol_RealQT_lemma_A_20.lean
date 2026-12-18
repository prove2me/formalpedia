-- Prove2me | solution 1 for RealQT.lemma_A_20
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:45:17.195558+00:00
-- url     : https://prove2.me/submissions/8c846f17-d280-4fef-962a-04f5fcc2dfac

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_f1.hex_83.Def_RealQT_nGamma
import Definitions.hex_68.hex_98.Def_RealQT_blockKron
import Definitions.hex_3c.hex_ed.Def_RealQT_rprodBlocks
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Definitions.hex_55.hex_62.Def_RealQT_IsOpIndep
import Definitions.hex_2d.hex_85.Def_RealQT_reloc
import Theorems.hex_a9.hex_f7.Thm_RealQT_proposition_A_7
import Theorems.hex_7b.hex_cd.Thm_RealQT_proposition_B_3
import Theorems.hex_0e.hex_12.Thm_RealQT_lemma_A_19

set_option autoImplicit false

open scoped Kronecker Matrix ComplexOrder

open RealQT

namespace A13Aux

/-- `ι(b) = i^b`. -/
noncomputable def iota (b : Fin 2) : ℂ := if b = 1 then Complex.I else 1

/-- `μ(c) = i^{|c|}`. -/
noncomputable def mu {F : Type*} [Fintype F] (c : F → Fin 2) : ℂ := ∏ i, iota (c i)

lemma iota_conj_mul (b : Fin 2) : starRingEnd ℂ (iota b) * iota b = 1 := by
  fin_cases b <;> simp [iota, Complex.conj_I]

lemma I2_eq (a b : Fin 2) : I2 a b = (starRingEnd ℂ (iota a) * iota b).re := by
  fin_cases a <;> fin_cases b <;> simp [I2, iota, Complex.conj_I]

lemma J2_eq (a b : Fin 2) : J2 a b = (Complex.I * (starRingEnd ℂ (iota a) * iota b)).re := by
  fin_cases a <;> fin_cases b <;> simp [J2, iota, Complex.conj_I]

lemma mu_snoc {m : ℕ} (x : Fin (m + 1) → Fin 2) :
    mu x = mu (Fin.init x) * iota (x (Fin.last m)) := by
  unfold mu
  rw [Fin.prod_univ_castSucc]
  rfl

/-- Closed form of `Ī⁽ᴺ⁾` and `J̄⁽ᴺ⁾`. -/
lemma IJbar_closed (N : ℕ) (hN : 1 ≤ N) (x y : Fin N → Fin 2) :
    Ibar N x y = (1 / 2 : ℝ) ^ (N - 1) * (starRingEnd ℂ (mu x) * mu y).re ∧
    Jbar N x y = (1 / 2 : ℝ) ^ (N - 1) * (Complex.I * (starRingEnd ℂ (mu x) * mu y)).re := by
  induction N, hN using Nat.le_induction with
  | base =>
    have hx : mu x = iota (x 0) := by simp [mu]
    have hy : mu y = iota (y 0) := by simp [mu]
    rw [hx, hy]
    refine ⟨?_, ?_⟩
    · show I2 (x 0) (y 0) = _
      rw [I2_eq]; simp
    · show J2 (x 0) (y 0) = _
      rw [J2_eq]; simp
  | succ m hm ih =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hI : Ibar (m' + 1 + 1) x y = (1 / 2 : ℝ) *
        (Ibar (m' + 1) (Fin.init x) (Fin.init y) * I2 (x (Fin.last _)) (y (Fin.last _)) -
         Jbar (m' + 1) (Fin.init x) (Fin.init y) * J2 (x (Fin.last _)) (y (Fin.last _))) := rfl
    have hJ : Jbar (m' + 1 + 1) x y = (1 / 2 : ℝ) *
        (Jbar (m' + 1) (Fin.init x) (Fin.init y) * I2 (x (Fin.last _)) (y (Fin.last _)) +
         Ibar (m' + 1) (Fin.init x) (Fin.init y) * J2 (x (Fin.last _)) (y (Fin.last _))) := rfl
    obtain ⟨ih1, ih2⟩ := ih (Fin.init x) (Fin.init y)
    rw [hI, hJ, ih1, ih2, I2_eq, J2_eq, mu_snoc x, mu_snoc y]
    simp only [Nat.add_sub_cancel]
    set u := starRingEnd ℂ (mu (Fin.init x)) * mu (Fin.init y)
    set v := starRingEnd ℂ (iota (x (Fin.last (m' + 1)))) * iota (y (Fin.last (m' + 1)))
    have e : starRingEnd ℂ (mu (Fin.init x) * iota (x (Fin.last (m' + 1)))) *
        (mu (Fin.init y) * iota (y (Fin.last (m' + 1)))) = u * v := by
      rw [map_mul]; ring
    rw [e]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    constructor <;> ring

/-- The closed form on folds labelled by a linearly ordered set. -/
lemma IJbarOn_closed (F : Type*) [Fintype F] [LinearOrder F] (hF : 1 ≤ Fintype.card F)
    (a a' : F → Fin 2) :
    IbarOn F a a' = (1 / 2 : ℝ) ^ (Fintype.card F - 1) * (starRingEnd ℂ (mu a) * mu a').re ∧
    JbarOn F a a' = (1 / 2 : ℝ) ^ (Fintype.card F - 1) *
      (Complex.I * (starRingEnd ℂ (mu a) * mu a')).re := by
  have hmu : ∀ c : F → Fin 2,
      mu ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2))).symm c) = mu c := by
    intro c
    unfold mu
    exact (orderEnum F).prod_comp (fun i => iota (c i))
  have h := IJbar_closed (Fintype.card F) hF
    ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2))).symm a)
    ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2))).symm a')
  rw [hmu, hmu] at h
  exact h

end A13Aux

namespace A13Aux

lemma pw_symm_apply (F : Type*) [Fintype F] [LinearOrder F] (κ : F → Type*) (a : F → Fin 2)
    (x : ∀ i, κ i) :
    (pwEquiv F κ).symm (phaseSplit F κ (a, x)) =
      ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2))).symm a, x) := by
  rw [Equiv.symm_apply_eq]
  show phaseSplit F κ (a, x) = phaseSplit F κ
    ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2)))
      ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2))).symm a), x)
  rw [Equiv.apply_symm_apply]

lemma mu_arrow (F : Type*) [Fintype F] [LinearOrder F] (c : F → Fin 2) :
    mu ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2))).symm c) = mu c := by
  unfold mu
  exact (orderEnum F).prod_comp (fun i => iota (c i))

/-- Closed form of `Γ̄` in the party-wise layout. -/
lemma nGammaPW_apply {F : Type*} [Fintype F] [LinearOrder F] {κ : F → Type*}
    (hF : 1 ≤ Fintype.card F) (A : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) (a a' : F → Fin 2)
    (x y : ∀ i, κ i) :
    nGammaPW A (phaseSplit F κ (a, x)) (phaseSplit F κ (a', y)) =
      (1 / 2 : ℝ) ^ (Fintype.card F - 1) * (A x y * (starRingEnd ℂ (mu a) * mu a')).re := by
  unfold nGammaPW
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, pw_symm_apply, pw_symm_apply]
  unfold nGamma
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.map_apply]
  obtain ⟨h1, h2⟩ := IJbar_closed (Fintype.card F) hF
    ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2))).symm a)
    ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2))).symm a')
  rw [h1, h2, mu_arrow, mu_arrow]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

/-- Closed form of `Ī ⊗ 1` in the party-wise layout. -/
lemma IbarPW_apply {F : Type*} [Fintype F] [LinearOrder F] {κ : F → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (hF : 1 ≤ Fintype.card F) (a a' : F → Fin 2) (x y : ∀ i, κ i) :
    IbarPW F κ (phaseSplit F κ (a, x)) (phaseSplit F κ (a', y)) =
      (1 / 2 : ℝ) ^ (Fintype.card F - 1) * (starRingEnd ℂ (mu a) * mu a').re *
        (if x = y then 1 else 0) := by
  unfold IbarPW
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, pw_symm_apply, pw_symm_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  obtain ⟨h1, _⟩ := IJbar_closed (Fintype.card F) hF
    ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2))).symm a)
    ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2))).symm a')
  rw [h1, mu_arrow, mu_arrow]

lemma prod_sum_univ'' {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] {R : Type*} [CommSemiring R]
    (f : ∀ i, β i → R) :
    ∏ i, ∑ j, f i j = ∑ x : ∀ i, β i, ∏ i, f i (x i) := by
  rw [Finset.prod_univ_sum]
  simp

lemma sum_mu_sq (F : Type*) [Fintype F] [DecidableEq F] [Nonempty F] :
    ∑ c : F → Fin 2, mu c * mu c = 0 := by
  have h : ∀ c : F → Fin 2, mu c * mu c = ∏ i, (iota (c i) * iota (c i)) := by
    intro c; unfold mu; rw [← Finset.prod_mul_distrib]
  simp only [h]
  rw [← prod_sum_univ'' (fun (_ : F) (b : Fin 2) => iota b * iota b)]
  have h0 : ∑ b : Fin 2, iota b * iota b = 0 := by
    simp [Fin.sum_univ_two, iota]
  rw [h0]
  obtain ⟨i⟩ := ‹Nonempty F›
  exact Finset.prod_eq_zero (Finset.mem_univ i) rfl

lemma sum_normSq_mu (F : Type*) [Fintype F] [DecidableEq F] :
    ∑ c : F → Fin 2, starRingEnd ℂ (mu c) * mu c = 2 ^ Fintype.card F := by
  have h : ∀ c : F → Fin 2, starRingEnd ℂ (mu c) * mu c = 1 := by
    intro c
    unfold mu
    rw [map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => iota_conj_mul (c i)
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  push_cast
  ring

/-- The key sum: `Σ_c μ(c) · 2^{1-N} Re(z conj(μ c) w) = z w`. -/
lemma key_sum (F : Type*) [Fintype F] [DecidableEq F] [Nonempty F] (z w : ℂ) :
    ∑ c : F → Fin 2, mu c *
      (((1 / 2 : ℝ) ^ (Fintype.card F - 1) * (z * (starRingEnd ℂ (mu c) * w)).re : ℝ) : ℂ) =
      z * w := by
  have hre : ∀ u : ℂ, ((u.re : ℝ) : ℂ) = (u + starRingEnd ℂ u) / 2 := by
    intro u; rw [Complex.re_eq_add_conj]
  have hN : 1 ≤ Fintype.card F := Fintype.card_pos
  have expand : ∀ c : F → Fin 2, mu c *
      (((1 / 2 : ℝ) ^ (Fintype.card F - 1) * (z * (starRingEnd ℂ (mu c) * w)).re : ℝ) : ℂ) =
      ((1 / 2 : ℝ) ^ (Fintype.card F - 1) : ℂ) / 2 *
        (z * w * (starRingEnd ℂ (mu c) * mu c) + starRingEnd ℂ (z * w) * (mu c * mu c)) := by
    intro c
    push_cast
    rw [hre]
    simp only [map_mul, Complex.conj_conj]
    ring
  simp only [expand]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_normSq_mu, sum_mu_sq, mul_zero, add_zero]
  have h2r : (1 / 2 : ℝ) ^ (Fintype.card F - 1) / 2 * 2 ^ Fintype.card F = 1 := by
    obtain ⟨k, hk⟩ : ∃ k, Fintype.card F = k + 1 := ⟨Fintype.card F - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, pow_succ]
    calc (1 / 2 : ℝ) ^ k / 2 * (2 ^ k * 2) = (1 / 2 : ℝ) ^ k * 2 ^ k := by ring
      _ = 1 := by rw [← mul_pow]; norm_num
  have h2 : ((1 / 2 : ℝ) ^ (Fintype.card F - 1) : ℂ) / 2 * (2 : ℂ) ^ Fintype.card F = 1 := by
    exact_mod_cast h2r
  calc ((1 / 2 : ℝ) ^ (Fintype.card F - 1) : ℂ) / 2 * (z * w * 2 ^ Fintype.card F)
      = z * w * (((1 / 2 : ℝ) ^ (Fintype.card F - 1) : ℂ) / 2 * (2 : ℂ) ^ Fintype.card F) := by
        ring
    _ = z * w := by rw [h2, mul_one]

end A13Aux

namespace A13Aux

variable {n m : ℕ}

/-- Regrouping the phase coordinates into the blocks of `b`. -/
def bEquiv2 (b : Fin n → Fin m) :
    (Fin n → Fin 2) ≃ (∀ t, ({i // b i = t} → Fin 2)) where
  toFun u t := fun i => u i.1
  invFun W i := W (b i) ⟨i, rfl⟩
  left_inv u := rfl
  right_inv W := by
    funext t i
    obtain ⟨i, hi⟩ := i
    subst hi
    rfl

lemma restrict_symm2 (b : Fin n → Fin m) (W : ∀ t, ({i // b i = t} → Fin 2)) (t : Fin m) :
    (fun i : {i // b i = t} => (bEquiv2 b).symm W i.1) = W t :=
  congrFun ((bEquiv2 b).apply_symm_apply W) t

lemma mu_blocks (b : Fin n → Fin m) (c : Fin n → Fin 2) :
    mu c = ∏ t, mu (fun i : {i // b i = t} => c i.1) := by
  unfold mu
  exact (Fintype.prod_fiberwise b (fun i => iota (c i))).symm

lemma sum_blocks {R : Type*} [CommSemiring R] (b : Fin n → Fin m)
    (g : ∀ t, ({i // b i = t} → Fin 2) → R) :
    ∑ c : Fin n → Fin 2, ∏ t, g t (fun i : {i // b i = t} => c i.1) =
      ∏ t, ∑ d : {i // b i = t} → Fin 2, g t d := by
  rw [← (bEquiv2 b).symm.sum_comp]
  simp only [restrict_symm2]
  exact (prod_sum_univ'' g).symm

/-- Absorption on the right: `rep(Z) Ī = rep(Z)` in closed form. -/
lemma right_absorb (F : Type*) [Fintype F] [DecidableEq F] [Nonempty F] (Z : ℂ)
    (a a' : F → Fin 2) :
    ∑ c : F → Fin 2, ((1 / 2 : ℝ) ^ (Fintype.card F - 1) *
        (Z * (starRingEnd ℂ (mu a) * mu c)).re) *
      ((1 / 2 : ℝ) ^ (Fintype.card F - 1) * (starRingEnd ℂ (mu c) * mu a').re) =
      (1 / 2 : ℝ) ^ (Fintype.card F - 1) * (Z * (starRingEnd ℂ (mu a) * mu a')).re := by
  set N := Fintype.card F
  have hterm : ∀ c : F → Fin 2, ((1 / 2 : ℝ) ^ (N - 1) * (Z * (starRingEnd ℂ (mu a) * mu c)).re) *
      ((1 / 2 : ℝ) ^ (N - 1) * (starRingEnd ℂ (mu c) * mu a').re) =
      ((((1 / 2 : ℝ) ^ (N - 1) : ℝ) : ℂ) * (Z * starRingEnd ℂ (mu a)) *
        (mu c * ((((1 / 2 : ℝ) ^ (N - 1) * (1 * (starRingEnd ℂ (mu c) * mu a')).re : ℝ)) : ℂ))).re := by
    intro c
    rw [one_mul, show ((((1 / 2 : ℝ) ^ (N - 1) : ℝ) : ℂ) * (Z * starRingEnd ℂ (mu a)) *
        (mu c * ((((1 / 2 : ℝ) ^ (N - 1) * (starRingEnd ℂ (mu c) * mu a').re : ℝ)) : ℂ))) =
        (((1 / 2 : ℝ) ^ (N - 1) : ℝ) : ℂ) * (Z * (starRingEnd ℂ (mu a) * mu c)) *
          ((((1 / 2 : ℝ) ^ (N - 1) * (starRingEnd ℂ (mu c) * mu a').re : ℝ)) : ℂ) by ring,
      Complex.re_mul_ofReal, Complex.re_ofReal_mul]
  simp only [hterm]
  rw [← Complex.re_sum, ← Finset.mul_sum, key_sum F 1 (mu a')]
  rw [show (((1 / 2 : ℝ) ^ (N - 1) : ℝ) : ℂ) * (Z * starRingEnd ℂ (mu a)) * (1 * mu a') =
    (((1 / 2 : ℝ) ^ (N - 1) : ℝ) : ℂ) * (Z * (starRingEnd ℂ (mu a) * mu a')) by ring,
    Complex.re_ofReal_mul]

/-- The block phase identity, left multiplication: `Ī (⊗_t rep(z_t)) = rep(∏ z_t)`. -/
lemma left_block (b : Fin n → Fin m) (hb : Function.Surjective b) (z : Fin m → ℂ)
    (a c' : Fin n → Fin 2) :
    ∑ c : Fin n → Fin 2, ((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) *
        (starRingEnd ℂ (mu a) * mu c).re) *
      ∏ t, ((1 / 2 : ℝ) ^ (Fintype.card {i // b i = t} - 1) *
        (z t * (starRingEnd ℂ (mu (fun i : {i // b i = t} => c i.1)) *
          mu (fun i : {i // b i = t} => c' i.1))).re) =
      (1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) *
        ((∏ t, z t) * (starRingEnd ℂ (mu a) * mu c')).re := by
  set Y : ∀ t, ({i // b i = t} → Fin 2) → ℝ := fun t d =>
    (1 / 2 : ℝ) ^ (Fintype.card {i // b i = t} - 1) *
      (z t * (starRingEnd ℂ (mu d) * mu (fun i : {i // b i = t} => c' i.1))).re with hY
  change ∑ c : Fin n → Fin 2, ((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) *
        (starRingEnd ℂ (mu a) * mu c).re) * ∏ t, Y t (fun i : {i // b i = t} => c i.1) = _
  have hterm : ∀ c : Fin n → Fin 2, ((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) *
        (starRingEnd ℂ (mu a) * mu c).re) * ∏ t, Y t (fun i : {i // b i = t} => c i.1) =
      ((((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) : ℝ) : ℂ) * starRingEnd ℂ (mu a) *
        ∏ t, (mu (fun i : {i // b i = t} => c i.1) *
          ((Y t (fun i : {i // b i = t} => c i.1) : ℝ) : ℂ))).re := by
    intro c
    have e1 : ∏ t, (mu (fun i : {i // b i = t} => c i.1) *
        ((Y t (fun i : {i // b i = t} => c i.1) : ℝ) : ℂ)) =
        mu c * ((∏ t, Y t (fun i : {i // b i = t} => c i.1) : ℝ) : ℂ) := by
      rw [Finset.prod_mul_distrib, ← mu_blocks b c, Complex.ofReal_prod]
    rw [e1, show (((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) : ℝ) : ℂ) * starRingEnd ℂ (mu a) *
        (mu c * ((∏ t, Y t (fun i : {i // b i = t} => c i.1) : ℝ) : ℂ)) =
        (((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) : ℝ) : ℂ) * (starRingEnd ℂ (mu a) * mu c) *
          ((∏ t, Y t (fun i : {i // b i = t} => c i.1) : ℝ) : ℂ) by ring,
      Complex.re_mul_ofReal, Complex.re_ofReal_mul]
  simp only [hterm]
  rw [← Complex.re_sum, ← Finset.mul_sum,
    sum_blocks b (fun t d => mu d * ((Y t d : ℝ) : ℂ))]
  have hkey : ∀ t, ∑ d : {i // b i = t} → Fin 2, mu d * ((Y t d : ℝ) : ℂ) =
      z t * mu (fun i : {i // b i = t} => c' i.1) := by
    intro t
    haveI : Nonempty {i // b i = t} := by
      obtain ⟨i, hi⟩ := hb t
      exact ⟨⟨i, hi⟩⟩
    exact key_sum {i // b i = t} (z t) _
  simp only [hkey]
  rw [Finset.prod_mul_distrib, ← mu_blocks,
    show (((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) : ℝ) : ℂ) * starRingEnd ℂ (mu a) *
      ((∏ t, z t) * mu c') =
      (((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) : ℝ) : ℂ) *
        ((∏ t, z t) * (starRingEnd ℂ (mu a) * mu c')) by ring,
    Complex.re_ofReal_mul]

end A13Aux

namespace A13Aux

/-- The block phase identity: `Γ̄(⊗_K F_t) = Ī (⊗_K Γ̄(F_t)) Ī` in the party-wise layout. -/
lemma block_identity {n m : ℕ} (hn : 1 ≤ n) (κ : Fin n → Type) [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (b : Fin n → Fin m) (hb : Function.Surjective b)
    (F : ∀ t, Matrix (BlockSpace κ b t) (BlockSpace κ b t) ℂ) :
    nGammaPW (blockKron b F) = rprodBlocks b (fun t => nGammaPW (F t)) := by
  unfold rprodBlocks
  have hn' : 1 ≤ Fintype.card (Fin n) := by simpa using hn
  set ps := phaseSplit (Fin n) κ with hps
  ext u v
  obtain ⟨⟨a, x⟩, rfl⟩ := ps.surjective u
  obtain ⟨⟨a', y⟩, rfl⟩ := ps.surjective v
  have hIP : ∀ (c c' : Fin n → Fin 2) (x1 y1 : ∀ i, κ i), IbarPW (Fin n) κ (ps (c, x1)) (ps (c', y1)) =
      (1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) * (starRingEnd ℂ (mu c) * mu c').re *
        (if x1 = y1 then 1 else 0) := fun c c' x1 y1 => IbarPW_apply hn' c c' x1 y1
  set z : Fin m → ℂ := fun t => F t (fun i => x i.1) (fun i => y i.1) with hz
  have hB : ∀ c c' : Fin n → Fin 2,
      blockKron b (fun t => nGammaPW (F t)) (ps (c, x)) (ps (c', y)) =
        ∏ t, ((1 / 2 : ℝ) ^ (Fintype.card {i // b i = t} - 1) *
          (z t * (starRingEnd ℂ (mu (fun i : {i // b i = t} => c i.1)) *
            mu (fun i : {i // b i = t} => c' i.1))).re) := by
    intro c c'
    simp only [blockKron, Matrix.of_apply]
    refine Finset.prod_congr rfl fun t _ => ?_
    haveI : Nonempty {i // b i = t} := by
      obtain ⟨i, hi⟩ := hb t
      exact ⟨⟨i, hi⟩⟩
    have ht : 1 ≤ Fintype.card {i // b i = t} := Fintype.card_pos
    exact nGammaPW_apply ht (F t) (fun i => c i.1) (fun i => c' i.1) (fun i => x i.1)
      (fun i => y i.1)
  have hL : ∀ c' : Fin n → Fin 2,
      (IbarPW (Fin n) κ * blockKron (κ := fun i => Fin 2 × κ i) b (fun t => nGammaPW (F t)))
        (ps (a, x)) (ps (c', y)) =
        (1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) *
          ((∏ t, z t) * (starRingEnd ℂ (mu a) * mu c')).re := by
    intro c'
    rw [Matrix.mul_apply, ← ps.sum_comp, Fintype.sum_prod_type]
    simp only [hIP, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    simp only [hB]
    exact left_block b hb z a c'
  rw [Matrix.mul_apply, ← ps.sum_comp, Fintype.sum_prod_type]
  simp only [hIP, hL, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [right_absorb (Fin n) (∏ t, z t) a a', nGammaPW_apply hn']
  rfl

end A13Aux

namespace A13Aux

lemma trace_submatrix_equiv' {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    (M : Matrix β β R) (e : α ≃ β) : (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact e.sum_comp (fun i => M i i)

lemma nGammaPW_psd {F : Type*} [Fintype F] [LinearOrder F] {κ : F → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (hF : 1 ≤ Fintype.card F)
    (A : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) (hA : A.PosSemidef) : (nGammaPW A).PosSemidef := by
  unfold nGammaPW
  rw [Matrix.reindex_apply]
  exact ((proposition_A_7 _ hF).2.2.2.1 A hA).submatrix _

lemma nGammaPW_trace {F : Type*} [Fintype F] [LinearOrder F] {κ : F → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (hF : 1 ≤ Fintype.card F)
    (A : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) (hA : A.IsHermitian) :
    (nGammaPW A).trace = 2 * A.trace.re := by
  unfold nGammaPW
  rw [Matrix.reindex_apply, trace_submatrix_equiv']
  have h := (proposition_A_7 _ hF).2.2.2.2.2.1 A hA
  rw [h, Complex.ofReal_re]
  ring

lemma blockKron_smul' {n p : ℕ} {κ : Fin n → Type*} {R : Type*} [CommSemiring R]
    (b : Fin n → Fin p) (c : Fin p → R)
    (M : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) R) :
    blockKron b (fun s => c s • M s) = (∏ s, c s) • blockKron b M := by
  ext u v
  simp only [blockKron, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

lemma blockKron_conjTranspose' {n p : ℕ} {κ : Fin n → Type*} (b : Fin n → Fin p)
    (M : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℂ) :
    (blockKron b M)ᴴ = blockKron b (fun s => (M s)ᴴ) := by
  ext u v
  simp only [Matrix.conjTranspose_apply, blockKron, Matrix.of_apply, star_prod]

lemma card_block_pos {n p : ℕ} (b : Fin n → Fin p) (hb : Function.Surjective b) (s : Fin p) :
    1 ≤ Fintype.card {i // b i = s} := by
  haveI : Nonempty {i // b i = s} := by
    obtain ⟨i, hi⟩ := hb s
    exact ⟨⟨i, hi⟩⟩
  exact Fintype.card_pos

end A13Aux


namespace A13Aux

variable {n p : ℕ}

/-- Regrouping the subsystems into the blocks of `b`. -/
def bEquivG {κ : Fin n → Type*} (b : Fin n → Fin p) : (∀ i, κ i) ≃ (∀ s, BlockSpace κ b s) where
  toFun u s := fun i => u i.1
  invFun W i := W (b i) ⟨i, rfl⟩
  left_inv u := rfl
  right_inv W := by
    funext s i
    obtain ⟨i, hi⟩ := i
    subst hi
    rfl

lemma restrict_symmG {κ : Fin n → Type*} (b : Fin n → Fin p) (W : ∀ s, BlockSpace κ b s)
    (s : Fin p) : (fun i : {i // b i = s} => (bEquivG b).symm W i.1) = W s :=
  congrFun ((bEquivG b).apply_symm_apply W) s

lemma sum_blocksG {κ : Fin n → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {R : Type*} [CommSemiring R] (b : Fin n → Fin p) (g : ∀ s, BlockSpace κ b s → R) :
    ∑ u : ∀ i, κ i, ∏ s, g s (fun i : {i // b i = s} => u i.1) = ∏ s, ∑ w, g s w := by
  rw [← (bEquivG b).symm.sum_comp]
  simp only [restrict_symmG]
  exact (prod_sum_univ'' g).symm

lemma nGammaPW_apply' {F : Type*} [Fintype F] [LinearOrder F] {κ : F → Type*}
    (hF : 1 ≤ Fintype.card F) (A : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) (u v : ∀ i, Fin 2 × κ i) :
    nGammaPW A u v = (1 / 2 : ℝ) ^ (Fintype.card F - 1) *
      (A (fun i => (u i).2) (fun i => (v i).2) *
        (starRingEnd ℂ (mu (fun i => (u i).1)) * mu (fun i => (v i).1))).re :=
  nGammaPW_apply hF A (fun i => (u i).1) (fun i => (v i).1) (fun i => (u i).2) (fun i => (v i).2)

lemma rprod_eq (hn : 1 ≤ n) (κ : Fin n → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (b : Fin n → Fin p) (hb : Function.Surjective b)
    (σ : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℂ) :
    (2 : ℝ) ^ (p - 1) • rprodBlocks b (fun s => (1 / 2 : ℝ) • nGammaPW (σ s)) =
      (1 / 2 : ℝ) • nGammaPW (blockKron b σ) := by
  have hp : 1 ≤ p := by
    have := (b ⟨0, hn⟩).isLt
    omega
  unfold rprodBlocks
  rw [blockKron_smul' b (fun _ => (1 / 2 : ℝ)), Matrix.mul_smul, Matrix.smul_mul,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_smul]
  have hb' := block_identity hn κ b hb σ
  unfold rprodBlocks at hb'
  rw [← hb']
  have hs : (2 : ℝ) ^ (p - 1) * (1 / 2) ^ p = 1 / 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, ← mul_assoc, ← mul_pow]
    norm_num
  rw [hs]

lemma sum_card_blocks (b : Fin n → Fin p) :
    ∑ s, Fintype.card {i // b i = s} = n := by
  have := Fintype.sum_fiberwise b (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_fin] at this
  exact this

/-- Trace factorization against Kronecker products of real symmetric matrices. -/
lemma kron_trace_factor (hn : 1 ≤ n) (κ : Fin n → Type) [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (b : Fin n → Fin p) (hb : Function.Surjective b)
    (σ : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℂ) (hσ : ∀ s, (σ s).IsHermitian)
    (L : ∀ s, Matrix (BlockSpace (fun i => Fin 2 × κ i) b s)
      (BlockSpace (fun i => Fin 2 × κ i) b s) ℝ) (hL : ∀ s, (L s)ᵀ = L s) :
    ((1 / 2 : ℝ) • nGammaPW (blockKron b σ) * blockKron b L).trace =
      ∏ s, ((1 / 2 : ℝ) • nGammaPW (σ s) * L s).trace := by
  have hn' : 1 ≤ Fintype.card (Fin n) := by simpa using hn
  -- the block summands
  set h : ∀ s, BlockSpace (fun i => Fin 2 × κ i) b s → BlockSpace (fun i => Fin 2 × κ i) b s → ℂ :=
    fun s u v => σ s (fun i => (u i).2) (fun i => (v i).2) *
      (starRingEnd ℂ (mu (fun i => (u i).1)) * mu (fun i => (v i).1)) * ((L s v u : ℝ) : ℂ)
    with hh
  set T : Fin p → ℂ := fun s => ∑ u, ∑ v, h s u v with hT
  -- each block sum is real
  have hTreal : ∀ s, T s = (((T s).re : ℝ) : ℂ) := by
    intro s
    have hc : starRingEnd ℂ (T s) = T s := by
      simp only [hT, hh, map_sum, map_mul, Complex.conj_conj, Complex.conj_ofReal]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      have h1 : starRingEnd ℂ (σ s (fun i => (v i).2) (fun i => (u i).2)) =
          σ s (fun i => (u i).2) (fun i => (v i).2) := by
        have := congrFun (congrFun (hσ s).eq (fun i => (u i).2)) (fun i => (v i).2)
        rw [Matrix.conjTranspose_apply] at this
        exact this
      have h2 : L s u v = L s v u := by
        have := congrFun (congrFun (hL s) v) u
        rw [Matrix.transpose_apply] at this
        exact this
      rw [h1, h2]
      ring
    exact (Complex.conj_eq_iff_re.mp hc).symm
  -- the block traces
  have hblock : ∀ s, ((1 / 2 : ℝ) • nGammaPW (σ s) * L s).trace =
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (Fintype.card {i // b i = s} - 1) * (T s).re := by
    intro s
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [mul_assoc]
    congr 1
    simp only [hT, hh, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [nGammaPW_apply' (card_block_pos b hb s), Complex.re_mul_ofReal]
    ring
  -- the full trace
  have hfull : ((1 / 2 : ℝ) • nGammaPW (blockKron b σ) * blockKron b L).trace =
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) * (∏ s, T s).re := by
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [mul_assoc]
    congr 1
    have hsum : ∏ s, T s = ∑ u : ∀ i, Fin 2 × κ i, ∑ v : ∀ i, Fin 2 × κ i,
        ∏ s, h s (fun i : {i // b i = s} => u i.1) (fun i : {i // b i = s} => v i.1) := by
      have e1 : ∀ u : ∀ i, Fin 2 × κ i, ∑ v : ∀ i, Fin 2 × κ i,
          ∏ s, h s (fun i : {i // b i = s} => u i.1) (fun i : {i // b i = s} => v i.1) =
          ∏ s, ∑ w, h s (fun i : {i // b i = s} => u i.1) w := fun u =>
        sum_blocksG (κ := fun i => Fin 2 × κ i) b
          (fun s w => h s (fun i : {i // b i = s} => u i.1) w)
      simp only [e1]
      rw [sum_blocksG (κ := fun i => Fin 2 × κ i) b (fun s w' => ∑ w, h s w' w)]
    rw [hsum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [nGammaPW_apply' hn']
    have e2 : ∏ s, h s (fun i : {i // b i = s} => u i.1) (fun i : {i // b i = s} => v i.1) =
        (blockKron b σ (fun i => (u i).2) (fun i => (v i).2) *
          (starRingEnd ℂ (mu (fun i => (u i).1)) * mu (fun i => (v i).1))) *
          ((blockKron b L v u : ℝ) : ℂ) := by
      simp only [hh, blockKron, Matrix.of_apply, Finset.prod_mul_distrib, Complex.ofReal_prod]
      rw [mu_blocks b (fun i => (u i).1), mu_blocks b (fun i => (v i).1), map_prod]
    rw [e2, Complex.re_mul_ofReal]
    ring
  rw [hfull]
  simp only [hblock]
  have hprod : ∏ s, T s = ((∏ s, (T s).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun s _ => hTreal s
  rw [hprod, Complex.ofReal_re, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  congr 1
  -- the powers of two
  have hp : p ≤ n := by
    have h1 := sum_card_blocks b
    have : ∑ _s : Fin p, 1 ≤ ∑ s, Fintype.card {i // b i = s} :=
      Finset.sum_le_sum fun s _ => card_block_pos b hb s
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
    omega
  have hpow : ∏ s, (1 / 2 : ℝ) ^ (Fintype.card {i // b i = s} - 1) =
      (1 / 2 : ℝ) ^ (n - p) := by
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    have h1 := sum_card_blocks b
    have h2 : ∀ s, 1 ≤ Fintype.card {i // b i = s} := card_block_pos b hb
    have h3 : ∑ s, (Fintype.card {i // b i = s} - 1) + ∑ _s : Fin p, 1 = n := by
      rw [← Finset.sum_add_distrib]
      calc ∑ s, (Fintype.card {i // b i = s} - 1 + 1) = ∑ s, Fintype.card {i // b i = s} :=
            Finset.sum_congr rfl fun s _ => Nat.sub_add_cancel (h2 s)
        _ = n := h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h3
    omega
  rw [hpow]
  simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  calc (1 / 2 : ℝ) * (1 / 2) ^ (n - 1) = (1 / 2) ^ n := by
        rw [← pow_succ']; congr 1; omega
    _ = (1 / 2) ^ p * (1 / 2) ^ (n - p) := by rw [← pow_add]; congr 1; omega

end A13Aux

namespace A13Aux

variable {n p : ℕ}

lemma blockKron_mulG {κ : Fin n → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {R : Type*} [CommSemiring R] (b : Fin n → Fin p)
    (M N : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) R) :
    blockKron b M * blockKron b N = blockKron b (fun s => M s * N s) := by
  ext u v
  simp only [Matrix.mul_apply, blockKron, Matrix.of_apply]
  rw [← (bEquivG b).symm.sum_comp]
  simp only [restrict_symmG]
  simp_rw [← Finset.prod_mul_distrib]
  exact (prod_sum_univ'' (fun s j => M s (fun i => u i.1) j * N s j (fun i => v i.1))).symm

lemma blockKron_oneG {κ : Fin n → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {R : Type*} [CommSemiring R] (b : Fin n → Fin p) :
    blockKron b (fun s => (1 : Matrix (BlockSpace κ b s) (BlockSpace κ b s) R)) = 1 := by
  ext u v
  simp only [blockKron, Matrix.of_apply]
  by_cases h : u = v
  · subst h; simp
  · rw [Matrix.one_apply_ne h]
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ v i := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    refine Finset.prod_eq_zero (Finset.mem_univ (b i)) ?_
    apply Matrix.one_apply_ne
    intro heq
    exact hi (congrFun heq ⟨i, rfl⟩)

lemma trace_blockKronG {κ : Fin n → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {R : Type*} [CommSemiring R] (b : Fin n → Fin p)
    (M : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) R) :
    (blockKron b M).trace = ∏ s, (M s).trace := by
  simp only [Matrix.trace, Matrix.diag, blockKron, Matrix.of_apply]
  rw [← (bEquivG b).symm.sum_comp]
  simp only [restrict_symmG]
  exact (prod_sum_univ'' (fun s j => M s j j)).symm

open scoped MatrixOrder in
lemma blockKron_psd {κ : Fin n → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (b : Fin n → Fin p) (σ : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℂ)
    (hσ : ∀ s, (σ s).PosSemidef) : (blockKron b σ).PosSemidef := by
  set B : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℂ := fun s => CFC.sqrt (σ s) with hBd
  have hB : ∀ s, σ s = (B s)ᴴ * B s := by
    intro s
    have h0 : 0 ≤ σ s := (hσ s).nonneg
    have hS := CFC.sqrt_mul_sqrt_self (σ s) h0
    have hH : (B s)ᴴ = B s := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (σ s))).1
    rw [hH, hS]
  have e : blockKron b σ = (blockKron b B)ᴴ * blockKron b B := by
    rw [blockKron_conjTranspose', blockKron_mulG]
    congr 1
    funext s
    exact hB s
  rw [e]
  exact Matrix.posSemidef_conjTranspose_mul_self _

open scoped MatrixOrder in
lemma trace_mul_nonneg_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  have hB0 : 0 ≤ B := hB.nonneg
  have hS : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB0
  have hSh : (CFC.sqrt B)ᴴ = CFC.sqrt B :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).1
  rw [← hS, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have := hA.conjTranspose_mul_mul_same (CFC.sqrt B)
  rw [hSh] at this
  exact this.trace_nonneg

lemma symm_of_psd {ι : Type*} [Fintype ι] {G : Matrix ι ι ℝ} (hG : G.PosSemidef) : Gᵀ = G := by
  have h := hG.1
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h

end A13Aux


namespace A13Aux

variable {n p m : ℕ}

/-- Absorption on the left, in closed form. -/
lemma left_absorb (F : Type*) [Fintype F] [DecidableEq F] [Nonempty F] (Z : ℂ)
    (a a' : F → Fin 2) :
    ∑ c : F → Fin 2, ((1 / 2 : ℝ) ^ (Fintype.card F - 1) * (starRingEnd ℂ (mu a) * mu c).re) *
      ((1 / 2 : ℝ) ^ (Fintype.card F - 1) * (Z * (starRingEnd ℂ (mu c) * mu a')).re) =
      (1 / 2 : ℝ) ^ (Fintype.card F - 1) * (Z * (starRingEnd ℂ (mu a) * mu a')).re := by
  set N := Fintype.card F
  have hterm : ∀ c : F → Fin 2, ((1 / 2 : ℝ) ^ (N - 1) * (starRingEnd ℂ (mu a) * mu c).re) *
      ((1 / 2 : ℝ) ^ (N - 1) * (Z * (starRingEnd ℂ (mu c) * mu a')).re) =
      ((((1 / 2 : ℝ) ^ (N - 1) : ℝ) : ℂ) * starRingEnd ℂ (mu a) *
        (mu c * ((((1 / 2 : ℝ) ^ (N - 1) * (Z * (starRingEnd ℂ (mu c) * mu a')).re : ℝ)) : ℂ))).re := by
    intro c
    rw [show ((((1 / 2 : ℝ) ^ (N - 1) : ℝ) : ℂ) * starRingEnd ℂ (mu a) *
        (mu c * ((((1 / 2 : ℝ) ^ (N - 1) * (Z * (starRingEnd ℂ (mu c) * mu a')).re : ℝ)) : ℂ))) =
        (((1 / 2 : ℝ) ^ (N - 1) : ℝ) : ℂ) * (starRingEnd ℂ (mu a) * mu c) *
          ((((1 / 2 : ℝ) ^ (N - 1) * (Z * (starRingEnd ℂ (mu c) * mu a')).re : ℝ)) : ℂ) by ring,
      Complex.re_mul_ofReal, Complex.re_ofReal_mul]
  simp only [hterm]
  rw [← Complex.re_sum, ← Finset.mul_sum, key_sum F Z (mu a')]
  rw [show (((1 / 2 : ℝ) ^ (N - 1) : ℝ) : ℂ) * starRingEnd ℂ (mu a) * (Z * mu a') =
    (((1 / 2 : ℝ) ^ (N - 1) : ℝ) : ℂ) * (Z * (starRingEnd ℂ (mu a) * mu a')) by ring,
    Complex.re_ofReal_mul]

/-- `Ī Γ̄{A} Ī = Γ̄{A}` in the party-wise layout. -/
lemma absorb (hn : 1 ≤ n) (κ : Fin n → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (A : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) :
    IbarPW (Fin n) κ * nGammaPW A * IbarPW (Fin n) κ = nGammaPW A := by
  have hn' : 1 ≤ Fintype.card (Fin n) := by simpa using hn
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set ps := phaseSplit (Fin n) κ with hps
  ext u v
  obtain ⟨⟨a, x⟩, rfl⟩ := ps.surjective u
  obtain ⟨⟨a', y⟩, rfl⟩ := ps.surjective v
  have hIP : ∀ (c c' : Fin n → Fin 2) (x1 y1 : ∀ i, κ i),
      IbarPW (Fin n) κ (ps (c, x1)) (ps (c', y1)) =
        (1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) * (starRingEnd ℂ (mu c) * mu c').re *
          (if x1 = y1 then 1 else 0) := fun c c' x1 y1 => IbarPW_apply hn' c c' x1 y1
  have hG : ∀ (c c' : Fin n → Fin 2) (x1 y1 : ∀ i, κ i), nGammaPW A (ps (c, x1)) (ps (c', y1)) =
      (1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) * (A x1 y1 * (starRingEnd ℂ (mu c) * mu c')).re :=
    fun c c' x1 y1 => nGammaPW_apply hn' A c c' x1 y1
  have hL : ∀ c' : Fin n → Fin 2, (IbarPW (Fin n) κ * nGammaPW A) (ps (a, x)) (ps (c', y)) =
      (1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) * (A x y * (starRingEnd ℂ (mu a) * mu c')).re := by
    intro c'
    rw [Matrix.mul_apply, ← ps.sum_comp, Fintype.sum_prod_type]
    simp only [hIP, hG, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    exact left_absorb (Fin n) (A x y) a c'
  rw [Matrix.mul_apply, ← ps.sum_comp, Fintype.sum_prod_type]
  simp only [hIP, hL, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [right_absorb (Fin n) (A x y) a a', hG]

lemma nGamma_sum (N : ℕ) (hN : 1 ≤ N) {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (F : α → Matrix ι ι ℂ) : ∑ x, nGamma N (F x) = nGamma N (∑ x, F x) := by
  have hadd : ∀ A B : Matrix ι ι ℂ, nGamma N (A + B) = nGamma N A + nGamma N B := by
    intro A B
    have := (proposition_A_7 N hN).1 A B 1 1
    simpa using this
  have hzero : nGamma N (0 : Matrix ι ι ℂ) = 0 := by
    have := (proposition_A_7 N hN).1 (0 : Matrix ι ι ℂ) 0 0 0
    simpa using this
  let φ : Matrix ι ι ℂ →+ Matrix ((Fin N → Fin 2) × ι) ((Fin N → Fin 2) × ι) ℝ :=
    { toFun := nGamma N, map_zero' := hzero, map_add' := hadd }
  exact (map_sum φ F Finset.univ).symm

lemma blockKron_herm' (b : Fin n → Fin p) {κ : Fin n → Type*}
    (M : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℂ) (hM : ∀ s, (M s).IsHermitian) :
    (blockKron b M).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [blockKron_conjTranspose']
  congr 1
  funext s
  exact (hM s).eq

/-- Statistics of QT states and Hermitian block observables in the real picture. -/
lemma trace_stat (hn : 1 ≤ n) (κ : Fin n → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) (hρ : IsDensity ρ) (M : Matrix (∀ i, κ i) (∀ i, κ i) ℂ)
    (hM : M.IsHermitian) :
    (ρ * M).trace.re = ((1 / 2 : ℝ) • nGammaPW ρ * nGammaPW M).trace := by
  have hn' : 1 ≤ Fintype.card (Fin n) := by simpa using hn
  have h7 := (proposition_A_7 (Fintype.card (Fin n)) hn').2.2.2.2.2.2 ρ M hρ.1.1 hM
  have hT : (nGamma (Fintype.card (Fin n)) ρ)ᵀ = nGamma (Fintype.card (Fin n)) ρ := by
    rw [← (proposition_A_7 (Fintype.card (Fin n)) hn').2.2.1 ρ, hρ.1.1.eq]
  rw [hρ.1.1.eq, hT] at h7
  rw [h7, Complex.ofReal_re, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  unfold nGammaPW
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    trace_submatrix_equiv']
  ring

/-- The real image of a product of QT source states: a state, operationally independent,
with factorizing statistics. -/
lemma image_product (hn : 1 ≤ n) (κ : Fin n → Type) [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (b : Fin n → Fin p) (hb : Function.Surjective b)
    (σ : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℂ) (hσ : ∀ s, IsDensity (σ s)) :
    IsDensity ((1 / 2 : ℝ) • nGammaPW (blockKron b σ)) ∧
      IsOpIndep b ((1 / 2 : ℝ) • nGammaPW (blockKron b σ)) := by
  have hn' : 1 ≤ Fintype.card (Fin n) := by simpa using hn
  have hfac := kron_trace_factor hn κ b hb σ (fun s => (hσ s).1.1)
  have hloc : ∀ s, ((1 / 2 : ℝ) • nGammaPW (σ s)).trace = 1 := by
    intro s
    have h : (nGammaPW (σ s)).trace = 2 * (σ s).trace.re :=
      nGammaPW_trace (card_block_pos b hb s) (σ s) (hσ s).1.1
    rw [Matrix.trace_smul, smul_eq_mul, h, (hσ s).2, Complex.one_re]
    norm_num
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (nGammaPW_psd hn' _ (blockKron_psd b σ fun s => (hσ s).1)).smul (by norm_num)
  · have hH : (blockKron b σ).IsHermitian := blockKron_herm' b σ fun s => (hσ s).1.1
    have h := nGammaPW_trace hn' (blockKron b σ) hH
    rw [Matrix.trace_smul, smul_eq_mul, h, trace_blockKronG,
      Finset.prod_eq_one (fun s _ => (hσ s).2), Complex.one_re]
    norm_num
  · intro Xs As _ F hF
    refine ⟨fun s x a => ((1 / 2 : ℝ) • nGammaPW (σ s) * F s x a).trace, fun s x a => ?_,
      fun s x => ?_, fun x a => ?_⟩
    · exact trace_mul_nonneg_real
        ((nGammaPW_psd (card_block_pos b hb s) _ (hσ s).1).smul (by norm_num)) ((hF s x).1 a)
    · rw [← Matrix.trace_sum, ← Matrix.mul_sum, (hF s x).2, Matrix.mul_one]
      exact hloc s
    · rw [RCLike.re_to_real]
      exact hfac _ (fun s => symm_of_psd ((hF s (x s)).1 (a s)))

end A13Aux

namespace A13Aux

lemma mu_conj_mul {F : Type*} [Fintype F] (c : F → Fin 2) : starRingEnd ℂ (mu c) * mu c = 1 := by
  unfold mu
  rw [map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => iota_conj_mul (c i)

lemma trace_Ibar (N : ℕ) (hN : 1 ≤ N) : (Ibar N).trace = 2 := by
  simp only [Matrix.trace, Matrix.diag]
  have h : ∀ s : Fin N → Fin 2, Ibar N s s = (1 / 2 : ℝ) ^ (N - 1) := by
    intro s
    rw [(IJbar_closed N hN s s).1, mu_conj_mul, Complex.one_re, mul_one]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul]
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  push_cast
  have h2 : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
  calc (2 : ℝ) ^ k * 2 * (1 / 2) ^ k = ((2 : ℝ) ^ k * (1 / 2) ^ k) * 2 := by ring
    _ = 2 := by rw [h2, one_mul]

lemma trace_Jbar (N : ℕ) (hN : 1 ≤ N) : (Jbar N).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag]
  have h : ∀ s : Fin N → Fin 2, Jbar N s s = 0 := by
    intro s
    rw [(IJbar_closed N hN s s).2, mu_conj_mul, mul_one, Complex.I_re, mul_zero]
  simp [h]

/-- `τ(Γ̄{B}) = 1 ⊗ Re B + J_j ⊗ Im B`. -/
lemma reloc_apply (N : ℕ) (hN : 1 ≤ N) {ι : Type*} [Fintype ι] [DecidableEq ι] (j : Fin N)
    (B : Matrix ι ι ℂ) (c' c : Fin N → Fin 2) (y x : ι) :
    reloc N j (nGamma N B) (c', y) (c, x) =
      (1 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ) c' c * (B y x).re + Jat j c' c * (B y x).im := by
  have hB3 := (proposition_B_3 N hN).1
  have tII : ∑ s, ∑ s', Ibar N s s' * Ibar N s' s = 2 := by
    have : (Ibar N * Ibar N).trace = 2 := by rw [← hB3.1, trace_Ibar N hN]
    simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply] using this
  have tIJ : ∑ s, ∑ s', Ibar N s s' * Jbar N s' s = 0 := by
    have : (Ibar N * Jbar N).trace = 0 := by rw [← hB3.2.2.2, trace_Jbar N hN]
    simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply] using this
  have tJI : ∑ s, ∑ s', Jbar N s s' * Ibar N s' s = 0 := by
    have : (Jbar N * Ibar N).trace = 0 := by rw [← hB3.2.2.1, trace_Jbar N hN]
    simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply] using this
  have tJJ : ∑ s, ∑ s', Jbar N s s' * Jbar N s' s = -2 := by
    have : (Jbar N * Jbar N).trace = -2 := by
      have h := hB3.2.1
      have : Jbar N * Jbar N = -Ibar N := by rw [h]; simp
      rw [this, Matrix.trace_neg, trace_Ibar N hN]
    simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply] using this
  unfold reloc ptrPhase
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  simp only [nGamma, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.map_apply]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have e1 : ∑ s, ∑ s', Ibar N s s' * (Ibar N s' s * (B y x).re + Jbar N s' s * (B y x).im) =
      2 * (B y x).re := by
    simp only [mul_add, Finset.sum_add_distrib]
    simp only [← mul_assoc, ← Finset.sum_mul]
    rw [tII, tIJ]; ring
  have e2 : ∑ s, ∑ s', Jbar N s s' * (Ibar N s' s * (B y x).re + Jbar N s' s * (B y x).im) =
      -2 * (B y x).im := by
    simp only [mul_add, Finset.sum_add_distrib]
    simp only [← mul_assoc, ← Finset.sum_mul]
    rw [tJI, tJJ]; ring
  have hP : ∑ s, ∑ x_1, ∑ x_2, 1 / 2 * (Ibar N s x_1 * (if y = x_2 then (1 : ℝ) else 0)) *
      (Ibar N x_1 s * (B x_2 x).re + Jbar N x_1 s * (B x_2 x).im) = (B y x).re := by
    have : ∀ s x_1, ∑ x_2, 1 / 2 * (Ibar N s x_1 * (if y = x_2 then (1 : ℝ) else 0)) *
        (Ibar N x_1 s * (B x_2 x).re + Jbar N x_1 s * (B x_2 x).im) =
        1 / 2 * (Ibar N s x_1 * (Ibar N x_1 s * (B y x).re + Jbar N x_1 s * (B y x).im)) := by
      intro s x_1
      simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      ring
    simp only [this, ← Finset.mul_sum]
    rw [e1]; ring
  have hQ : ∑ s, ∑ x_1, ∑ x_2, -(1 / 2) * (Jbar N s x_1 * (if y = x_2 then (1 : ℝ) else 0)) *
      (Ibar N x_1 s * (B x_2 x).re + Jbar N x_1 s * (B x_2 x).im) = (B y x).im := by
    have : ∀ s x_1, ∑ x_2, -(1 / 2) * (Jbar N s x_1 * (if y = x_2 then (1 : ℝ) else 0)) *
        (Ibar N x_1 s * (B x_2 x).re + Jbar N x_1 s * (B x_2 x).im) =
        -(1 / 2) * (Jbar N s x_1 * (Ibar N x_1 s * (B y x).re + Jbar N x_1 s * (B y x).im)) := by
      intro s x_1
      simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      ring
    simp only [this, ← Finset.mul_sum]
    rw [e2]; ring
  rw [hP, hQ]

end A13Aux

namespace A13Aux

lemma relocPW_apply {F : Type*} [Fintype F] [LinearOrder F] {κ : F → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (hF : 1 ≤ Fintype.card F) (j : F)
    (B : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) (c' c : F → Fin 2) (y x : ∀ i, κ i) :
    relocPW j B (phaseSplit F κ (c', y)) (phaseSplit F κ (c, x)) =
      (if ∀ i, i ≠ j → c' i = c i then 1 else 0) *
        (B y x * (starRingEnd ℂ (iota (c' j)) * iota (c j))).re := by
  classical
  unfold relocPW
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, pw_symm_apply, pw_symm_apply, reloc_apply _ hF]
  set o := orderEnum F with ho
  have hsymm : ∀ d : F → Fin 2,
      (Equiv.arrowCongr o (Equiv.refl (Fin 2))).symm d = fun k => d (o k) := fun d => rfl
  rw [hsymm, hsymm]
  have hoj : o (o.symm j) = j := o.apply_symm_apply j
  have hprod : ∏ k ∈ Finset.univ.erase (o.symm j), I2 (c' (o k)) (c (o k)) =
      if ∀ i, i ≠ j → c' i = c i then 1 else 0 := by
    simp only [I2, Matrix.one_apply]
    rw [Finset.prod_boole]
    congr 1
    apply propext
    constructor
    · intro h i hi
      have := h (o.symm i) (by
        rw [Finset.mem_erase]
        refine ⟨fun h' => hi ?_, Finset.mem_univ _⟩
        exact o.symm.injective h')
      simpa using this
    · intro h k hk
      rw [Finset.mem_erase] at hk
      exact h (o k) (fun h' => hk.1 (by rw [← h', o.symm_apply_apply]))
  simp only [Jat, Matrix.of_apply, hoj, hprod]
  have hone : (1 : Matrix (Fin (Fintype.card F) → Fin 2) (Fin (Fintype.card F) → Fin 2) ℝ)
      (fun k => c' (o k)) (fun k => c (o k)) = if c' = c then 1 else 0 := by
    rw [Matrix.one_apply]
    congr 1
    apply propext
    constructor
    · intro h
      funext i
      have := congrFun h (o.symm i)
      simpa using this
    · intro h; rw [h]
  rw [hone]
  by_cases h : ∀ i, i ≠ j → c' i = c i
  · rw [if_pos h]
    by_cases hj : c' j = c j
    · have hc : c' = c := by
        funext i
        by_cases hi : i = j
        · rw [hi, hj]
        · exact h i hi
      rw [if_pos hc, hc]
      have hc' : starRingEnd ℂ (iota (c j)) * iota (c j) = 1 := iota_conj_mul (c j)
      rw [hc']
      generalize c j = w
      fin_cases w <;> simp [J2]
    · have hc : c' ≠ c := fun hc => hj (by rw [hc])
      rw [if_neg hc]
      revert hj
      generalize c' j = u
      generalize c j = w
      intro hj
      fin_cases u <;> fin_cases w <;> simp_all [J2, iota, Complex.conj_I, Complex.mul_re]
  · rw [if_neg h]
    have hc : c' ≠ c := by
      intro hc
      apply h
      intro i _
      rw [hc]
    rw [if_neg hc]
    simp

lemma sum_agree_off {F : Type*} [Fintype F] [DecidableEq F] (j : F) (c : F → Fin 2)
    (f : (F → Fin 2) → ℂ) :
    ∑ c' : F → Fin 2, (if ∀ i, i ≠ j → c' i = c i then f c' else 0) =
      ∑ b : Fin 2, f (Function.update c j b) := by
  have h1 : ∀ b : Fin 2, f (Function.update c j b) =
      ∑ c' : F → Fin 2, if c' = Function.update c j b then f c' else 0 := by
    intro b
    rw [Finset.sum_ite_eq']
    simp
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ => ?_
  by_cases h : ∀ i, i ≠ j → c' i = c i
  · rw [if_pos h, Finset.sum_eq_single (c' j)]
    · rw [if_pos]
      funext i
      by_cases hi : i = j
      · subst hi; simp
      · rw [Function.update_of_ne hi]; exact h i hi
    · intro b _ hb
      rw [if_neg]
      intro hc
      apply hb
      have := congrFun hc j
      simpa using this.symm
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [if_neg h]
    refine (Finset.sum_eq_zero fun b _ => ?_).symm
    rw [if_neg]
    intro hc
    apply h
    intro i hi
    rw [hc, Function.update_of_ne hi]

lemma mu_conj_update {F : Type*} [Fintype F] [DecidableEq F] (j : F) (c : F → Fin 2)
    (b : Fin 2) :
    starRingEnd ℂ (mu c) * mu (Function.update c j b) =
      starRingEnd ℂ (iota (c j)) * iota b := by
  unfold mu
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (fun i => iota (Function.update c j b i)) (Finset.mem_univ j)]
  simp only [Function.update_self]
  have h : ∏ x ∈ Finset.univ.erase j, iota (Function.update c j b x) =
      ∏ x ∈ Finset.univ.erase j, iota (c x) :=
    Finset.prod_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [h, map_mul, map_prod]
  have h2 : (∏ x ∈ Finset.univ.erase j, starRingEnd ℂ (iota (c x))) *
      ∏ x ∈ Finset.univ.erase j, iota (c x) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => iota_conj_mul (c i)
  calc starRingEnd ℂ (iota (c j)) * (∏ x ∈ Finset.univ.erase j, starRingEnd ℂ (iota (c x))) *
        (iota b * ∏ x ∈ Finset.univ.erase j, iota (c x))
      = starRingEnd ℂ (iota (c j)) * iota b * ((∏ x ∈ Finset.univ.erase j,
          starRingEnd ℂ (iota (c x))) * ∏ x ∈ Finset.univ.erase j, iota (c x)) := by ring
    _ = starRingEnd ℂ (iota (c j)) * iota b := by rw [h2, mul_one]

lemma inner_two (z : ℂ) (b : Fin 2) :
    ∑ b' : Fin 2, starRingEnd ℂ (iota b) * iota b' *
      (((z * (starRingEnd ℂ (iota b') * iota b)).re : ℝ) : ℂ) = z := by
  apply Complex.ext <;> fin_cases b <;>
    simp [Fin.sum_univ_two, iota, Complex.conj_I, Complex.mul_re, Complex.mul_im]

/-- The phase sum of one relocalised block. -/
lemma block_reloc_sum {F : Type*} [Fintype F] [DecidableEq F] (j : F) (z : ℂ) :
    ∑ c : F → Fin 2, ∑ c' : F → Fin 2, starRingEnd ℂ (mu c) * mu c' *
      ((((if ∀ i, i ≠ j → c' i = c i then 1 else 0) *
        (z * (starRingEnd ℂ (iota (c' j)) * iota (c j))).re : ℝ)) : ℂ) =
      2 ^ Fintype.card F * z := by
  have h : ∀ c : F → Fin 2, ∑ c' : F → Fin 2, starRingEnd ℂ (mu c) * mu c' *
      ((((if ∀ i, i ≠ j → c' i = c i then 1 else 0) *
        (z * (starRingEnd ℂ (iota (c' j)) * iota (c j))).re : ℝ)) : ℂ) = z := by
    intro c
    have e : ∀ c' : F → Fin 2, starRingEnd ℂ (mu c) * mu c' *
        ((((if ∀ i, i ≠ j → c' i = c i then 1 else 0) *
          (z * (starRingEnd ℂ (iota (c' j)) * iota (c j))).re : ℝ)) : ℂ) =
        if ∀ i, i ≠ j → c' i = c i then starRingEnd ℂ (mu c) * mu c' *
          (((z * (starRingEnd ℂ (iota (c' j)) * iota (c j))).re : ℝ) : ℂ) else 0 := by
      intro c'
      split_ifs <;> simp
    simp only [e]
    rw [sum_agree_off j c (fun c' => starRingEnd ℂ (mu c) * mu c' *
      (((z * (starRingEnd ℂ (iota (c' j)) * iota (c j))).re : ℝ) : ℂ))]
    simp only [mu_conj_update, Function.update_self]
    exact inner_two z (c j)
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-- The block factors of `⊗_t τ_{j_t}(Γ̄{F_t})` in closed form. -/
noncomputable def Tr {n m : ℕ} {κ : Fin n → Type} (bM : Fin n → Fin m)
    (F : ∀ t, Matrix (BlockSpace κ bM t) (BlockSpace κ bM t) ℂ) (j : ∀ t, {i : Fin n // bM i = t})
    (x y : ∀ i, κ i) (t : Fin m) (c c' : {i // bM i = t} → Fin 2) : ℝ :=
  (if ∀ i, i ≠ j t → c' i = c i then 1 else 0) *
    (F t (fun i => y i.1) (fun i => x i.1) * (starRingEnd ℂ (iota (c' (j t))) * iota (c (j t)))).re

end A13Aux

open A13Aux in
theorem solution (n : ℕ) (hn : 1 ≤ n) (κ : Fin n → Type) [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (p m : ℕ) (bS : Fin n → Fin p) (hbS : Function.Surjective bS)
    (bM : Fin n → Fin m) (hbM : Function.Surjective bM) :
    (∀ ρs : ∀ s, Matrix (BlockSpace κ bS s) (BlockSpace κ bS s) ℂ, (∀ s, IsDensity (ρs s)) →
      IsDensity ((1 / 2 : ℝ) • nGammaPW (blockKron bS ρs)) ∧
      IsOpIndep bS ((1 / 2 : ℝ) • nGammaPW (blockKron bS ρs))) ∧
    (∀ (t : Fin m) (j : {i : Fin n // bM i = t}) (α : Type) [Fintype α]
        (F : α → Matrix (BlockSpace κ bM t) (BlockSpace κ bM t) ℂ),
      IsPOVM F → IsPOVM (fun x => relocPW j (F x))) ∧
    (∀ (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) (F : ∀ t, Matrix (BlockSpace κ bM t) (BlockSpace κ bM t) ℂ)
        (j : ∀ t, {i : Fin n // bM i = t}),
      IsDensity ρ → (∀ t, (F t).IsHermitian) →
      (ρ * blockKron bM F).trace.re =
        ((1 / 2 : ℝ) • nGammaPW ρ * blockKron bM (fun t => relocPW (j t) (F t))).trace) := by
  have hn' : 1 ≤ Fintype.card (Fin n) := by simpa using hn
  refine ⟨fun ρs hρs => image_product hn κ bS hbS ρs hρs, fun t j α _ F hF => ⟨fun x => ?_, ?_⟩,
    fun ρ F j hρ hF => ?_⟩
  · -- positivity
    have hN := card_block_pos bM hbM t
    show (relocPW j (F x)).PosSemidef
    unfold relocPW
    rw [Matrix.reindex_apply]
    exact ((lemma_A_19 _ hN _).2.2.2.1 _ (hF.1 x)).submatrix _
  · -- the sum is the identity
    have hN := card_block_pos bM hbM t
    have hlin := (lemma_A_19 _ hN ((orderEnum {i // bM i = t}).symm j) (ι := BlockSpace κ bM t)).1
    have hadd : ∀ A B : Matrix (BlockSpace κ bM t) (BlockSpace κ bM t) ℂ,
        reloc _ ((orderEnum {i // bM i = t}).symm j) (nGamma _ (A + B)) =
          reloc _ ((orderEnum {i // bM i = t}).symm j) (nGamma _ A) +
            reloc _ ((orderEnum {i // bM i = t}).symm j) (nGamma _ B) := by
      intro A B
      have := hlin A B 1 1
      simpa using this
    have hzero : reloc _ ((orderEnum {i // bM i = t}).symm j)
        (nGamma _ (0 : Matrix (BlockSpace κ bM t) (BlockSpace κ bM t) ℂ)) = 0 := by
      have := hlin 0 0 0 0
      simpa using this
    let φ : Matrix (BlockSpace κ bM t) (BlockSpace κ bM t) ℂ →+
        Matrix ((Fin (Fintype.card {i // bM i = t}) → Fin 2) × BlockSpace κ bM t)
          ((Fin (Fintype.card {i // bM i = t}) → Fin 2) × BlockSpace κ bM t) ℝ :=
      { toFun := fun A => reloc _ ((orderEnum {i // bM i = t}).symm j) (nGamma _ A)
        map_zero' := hzero
        map_add' := hadd }
    have hsum : ∑ x, reloc _ ((orderEnum {i // bM i = t}).symm j) (nGamma _ (F x)) =
        reloc _ ((orderEnum {i // bM i = t}).symm j) (nGamma _ (∑ x, F x)) :=
      (map_sum φ F Finset.univ).symm
    have h1 : ∑ x, relocPW j (F x) = Matrix.reindex (pwEquiv _ _) (pwEquiv _ _)
        (∑ x, reloc _ ((orderEnum {i // bM i = t}).symm j) (nGamma _ (F x))) := by
      unfold relocPW
      ext u v
      simp only [Matrix.sum_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      rfl
    rw [h1, hsum, hF.2, (lemma_A_19 _ hN _).2.2.2.2.1]
    ext u v
    simp [Matrix.reindex_apply, Matrix.one_apply]
  · -- the statistics
    set ps := phaseSplit (Fin n) κ with hps
    have hT : ∀ (a a' : Fin n → Fin 2) (x y : ∀ i, κ i),
        blockKron (κ := fun i => Fin 2 × κ i) bM (fun t => relocPW (j t) (F t)) (ps (a', y)) (ps (a, x)) =
          ∏ t, Tr bM F j x y t (fun i => a i.1) (fun i => a' i.1) := by
      intro a a' x y
      simp only [blockKron, Matrix.of_apply]
      refine Finset.prod_congr rfl fun t _ => ?_
      exact relocPW_apply (card_block_pos bM hbM t) (j t) (F t) (fun i => a' i.1) (fun i => a i.1)
        (fun i => y i.1) (fun i => x i.1)
    have hG : ∀ (a a' : Fin n → Fin 2) (x y : ∀ i, κ i), nGammaPW ρ (ps (a, x)) (ps (a', y)) =
        (1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) * (ρ x y * (starRingEnd ℂ (mu a) * mu a')).re :=
      fun a a' x y => nGammaPW_apply hn' ρ a a' x y
    have hphase : ∀ x y : ∀ i, κ i, ∑ a : Fin n → Fin 2, ∑ a' : Fin n → Fin 2,
        (1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) * (ρ x y * (starRingEnd ℂ (mu a) * mu a')).re *
          ∏ t, Tr bM F j x y t (fun i => a i.1) (fun i => a' i.1) =
        2 * (ρ x y * blockKron bM F y x).re := by
      intro x y
      have hterm : ∀ a a' : Fin n → Fin 2,
          (1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) * (ρ x y * (starRingEnd ℂ (mu a) * mu a')).re *
            ∏ t, Tr bM F j x y t (fun i => a i.1) (fun i => a' i.1) =
          ((((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) : ℝ) : ℂ) * ρ x y *
            ∏ t, (starRingEnd ℂ (mu (fun i : {i // bM i = t} => a i.1)) *
              mu (fun i : {i // bM i = t} => a' i.1) *
                ((Tr bM F j x y t (fun i => a i.1) (fun i => a' i.1) : ℝ) : ℂ))).re := by
        intro a a'
        have e1 : ∏ t, (starRingEnd ℂ (mu (fun i : {i // bM i = t} => a i.1)) *
              mu (fun i : {i // bM i = t} => a' i.1) *
                ((Tr bM F j x y t (fun i => a i.1) (fun i => a' i.1) : ℝ) : ℂ)) =
            starRingEnd ℂ (mu a) * mu a' *
              ((∏ t, Tr bM F j x y t (fun i => a i.1) (fun i => a' i.1) : ℝ) : ℂ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← map_prod, ← mu_blocks bM a,
            ← mu_blocks bM a', ← Complex.ofReal_prod]
        rw [e1, show (((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) : ℝ) : ℂ) * ρ x y *
            (starRingEnd ℂ (mu a) * mu a' *
              ((∏ t, Tr bM F j x y t (fun i => a i.1) (fun i => a' i.1) : ℝ) : ℂ)) =
            (((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) : ℝ) : ℂ) *
              (ρ x y * (starRingEnd ℂ (mu a) * mu a')) *
                ((∏ t, Tr bM F j x y t (fun i => a i.1) (fun i => a' i.1) : ℝ) : ℂ) by ring,
          Complex.re_mul_ofReal, Complex.re_ofReal_mul]
      simp only [hterm]
      simp only [← Complex.re_sum, ← Finset.mul_sum]
      have hinner : ∀ a : Fin n → Fin 2, ∑ a' : Fin n → Fin 2,
          ∏ t, (starRingEnd ℂ (mu (fun i : {i // bM i = t} => a i.1)) *
            mu (fun i : {i // bM i = t} => a' i.1) *
              ((Tr bM F j x y t (fun i => a i.1) (fun i => a' i.1) : ℝ) : ℂ)) =
          ∏ t, ∑ c' : {i // bM i = t} → Fin 2,
            (starRingEnd ℂ (mu (fun i : {i // bM i = t} => a i.1)) * mu c' *
              ((Tr bM F j x y t (fun i => a i.1) c' : ℝ) : ℂ)) := fun a =>
        sum_blocks bM (fun t c' => starRingEnd ℂ (mu (fun i : {i // bM i = t} => a i.1)) * mu c' *
          ((Tr bM F j x y t (fun i => a i.1) c' : ℝ) : ℂ))
      simp only [hinner]
      rw [sum_blocks bM (fun t c => ∑ c' : {i // bM i = t} → Fin 2,
        (starRingEnd ℂ (mu c) * mu c' * ((Tr bM F j x y t c c' : ℝ) : ℂ)))]
      have hblock : ∀ t, ∑ c : {i // bM i = t} → Fin 2, ∑ c' : {i // bM i = t} → Fin 2,
          starRingEnd ℂ (mu c) * mu c' * ((Tr bM F j x y t c c' : ℝ) : ℂ) =
          2 ^ Fintype.card {i // bM i = t} * F t (fun i => y i.1) (fun i => x i.1) := by
        intro t
        unfold Tr
        exact block_reloc_sum (j t) _
      simp only [hblock]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_card_blocks]
      have hbk : ∏ t, F t (fun i => y i.1) (fun i => x i.1) = blockKron bM F y x := rfl
      rw [hbk]
      rw [show (((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) : ℝ) : ℂ) * ρ x y *
          ((2 : ℂ) ^ n * blockKron bM F y x) =
          ((((1 / 2 : ℝ) ^ (Fintype.card (Fin n) - 1) * 2 ^ n : ℝ)) : ℂ) *
            (ρ x y * blockKron bM F y x) by push_cast; ring, Complex.re_ofReal_mul]
      congr 1
      rw [Fintype.card_fin]
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ, ← mul_assoc, ← mul_pow]
      norm_num
    -- assemble
    have sum_ps : ∀ f : (∀ i, Fin 2 × κ i) → ℝ, ∑ u, f u = ∑ a, ∑ x, f (ps (a, x)) := by
      intro f
      rw [← ps.sum_comp, Fintype.sum_prod_type]
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [sum_ps]
    simp only [sum_ps (fun v => nGammaPW ρ _ v * _), hG, hT]
    have reorder : ∀ g : (Fin n → Fin 2) → (∀ i, κ i) → (Fin n → Fin 2) → (∀ i, κ i) → ℝ,
        ∑ a, ∑ x, ∑ a', ∑ y, g a x a' y = ∑ x, ∑ y, ∑ a, ∑ a', g a x a' y := by
      intro g
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      calc ∑ a, ∑ a', ∑ y, g a x a' y = ∑ a, ∑ y, ∑ a', g a x a' y :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ y, ∑ a, ∑ a', g a x a' y := Finset.sum_comm
    rw [reorder]
    simp only [hphase]
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
