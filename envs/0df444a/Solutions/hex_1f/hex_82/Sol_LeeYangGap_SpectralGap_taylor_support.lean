-- Prove2me | solution 1 for LeeYangGap.SpectralGap.taylor_support
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:40:17.963675+00:00
-- url     : https://prove2.me/submissions/3bb237a3-686e-4db8-a648-55ffc2258013

import Mathlib
import Definitions.hex_fc.hex_60.Def_LeeYangGap_SpectralGap_Analytic
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section

namespace TSUPaux
section PartA
open Polynomial


noncomputable def Lg {S : Type*} [CommRing S] [Algebra ℂ S] (d : ℕ) (x : S) : S :=
  ∑ r ∈ Finset.Icc 1 d, ((-1 : ℂ) ^ (r + 1) / r) • x ^ r

def Gg {S : Type*} [CommRing S] (d : ℕ) (x : S) : S := ∑ j ∈ Finset.range d, (-x) ^ j

lemma Lg_map {S S' : Type*} [CommRing S] [Algebra ℂ S] [CommRing S'] [Algebra ℂ S']
    (φ : S →ₐ[ℂ] S') (d : ℕ) (x : S) : φ (Lg d x) = Lg d (φ x) := by
  simp [Lg, map_sum, map_smul, map_pow]

lemma Gg_mul {S : Type*} [CommRing S] (d : ℕ) (x : S) : (1 + x) * Gg d x = 1 - (-x) ^ d := by
  have := mul_neg_geom_sum (-x) d
  rw [sub_neg_eq_add] at this
  exact this

variable {A : Type*} [CommRing A] [IsDomain A] [CharZero A] [Algebra ℂ A]

lemma deriv_Lg (d : ℕ) (U : A[X]) :
    derivative (Lg d U) = Gg d U * derivative U := by
  induction d with
  | zero => simp [Lg, Gg]
  | succ d ih =>
    have e1 : Lg (d + 1) U = Lg d U + ((-1 : ℂ) ^ (d + 1 + 1) / ((d + 1 : ℕ) : ℂ)) • U ^ (d + 1) := by
      unfold Lg
      rw [Finset.sum_Icc_succ_top (by omega)]
    have e2 : Gg (d + 1) U = Gg d U + (-U) ^ d := by
      unfold Gg; rw [Finset.sum_range_succ]
    rw [e1, e2, derivative_add, ih, Algebra.smul_def, derivative_mul, derivative_pow]
    have hc : derivative (algebraMap ℂ A[X] ((-1 : ℂ) ^ (d + 1 + 1) / ((d + 1 : ℕ) : ℂ))) = 0 := by
      rw [Polynomial.algebraMap_apply]; exact derivative_C
    rw [hc]
    have key : algebraMap ℂ A[X] ((-1 : ℂ) ^ (d + 1 + 1) / ((d + 1 : ℕ) : ℂ)) * C ((d + 1 : ℕ) : A)
        = (-1) ^ d := by
      have hC : C ((d + 1 : ℕ) : A) = algebraMap ℂ A[X] ((d + 1 : ℕ) : ℂ) := by simp
      rw [hC, ← map_mul]
      · have : (-1 : ℂ) ^ (d + 1 + 1) / ((d + 1 : ℕ) : ℂ) * ((d + 1 : ℕ) : ℂ) = (-1) ^ d := by
          have hne : ((d + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
          field_simp
          ring
        rw [this]; simp
    have key2 : C ((d + 1 : ℕ) : A) = ((d + 1 : ℕ) : A[X]) := by simp
    simp only [Nat.add_sub_cancel]
    rw [neg_pow U d]
    linear_combination (U ^ d * derivative U) * key
    
lemma Lg_dvd (d : ℕ) (U : A[X]) (hU : X ∣ U) : X ∣ Lg d U := by
  unfold Lg
  refine Finset.dvd_sum (fun r hr => ?_)
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  rw [Algebra.smul_def]
  exact dvd_mul_of_dvd_right (dvd_pow hU (by omega)) _

lemma trunc_log (d : ℕ) (U V : A[X]) (hU : X ∣ U) (hV : X ∣ V) :
    X ^ (d + 1) ∣ Lg d (U + V + U * V) - Lg d U - Lg d V := by
  set W := U + V + U * V with hW
  have hWd : X ∣ W := by
    rw [hW]; exact dvd_add (dvd_add hU hV) (dvd_mul_of_dvd_left hU _)
  set f := Lg d W - Lg d U - Lg d V with hf
  have hf' : derivative f = Gg d W * derivative W - Gg d U * derivative U - Gg d V * derivative V := by
    rw [hf, derivative_sub, derivative_sub, deriv_Lg, deriv_Lg, deriv_Lg]
  have hW' : derivative W = derivative U * (1 + V) + derivative V * (1 + U) := by
    rw [hW, derivative_add, derivative_add, derivative_mul]; ring
  have hGU := Gg_mul d U
  have hGV := Gg_mul d V
  have hGW := Gg_mul d W
  have hiden : (1 + W) * derivative f = derivative U * (1 + V) * ((-U) ^ d - (-W) ^ d)
      + derivative V * (1 + U) * ((-V) ^ d - (-W) ^ d) := by
    rw [hf', hW']
    have h1W : 1 + W = (1 + U) * (1 + V) := by rw [hW]; ring
    rw [h1W] at hGW ⊢
    linear_combination (derivative U * (1 + V) + derivative V * (1 + U)) * hGW
      - (1 + V) * derivative U * hGU - (1 + U) * derivative V * hGV
  have pw : ∀ Y : A[X], X ∣ Y → X ^ d ∣ (-Y) ^ d := fun Y hY => pow_dvd_pow_of_dvd (dvd_neg.mpr hY) d
  have h1 : X ^ d ∣ (1 + W) * derivative f := by
    rw [hiden]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_sub (pw U hU) (pw W hWd)) _)
      (dvd_mul_of_dvd_right (dvd_sub (pw V hV) (pw W hWd)) _)
  have h2 : X ^ d ∣ derivative f := by
    have : derivative f = Gg d W * ((1 + W) * derivative f) + (-W) ^ d * derivative f := by
      linear_combination (-(derivative f)) * hGW
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_left (pw W hWd) _)
  have hf0 : X ∣ f := dvd_sub (dvd_sub (Lg_dvd d W hWd) (Lg_dvd d U hU)) (Lg_dvd d V hV)
  rw [X_pow_dvd_iff] at h2 ⊢
  intro j hj
  cases j with
  | zero => exact X_dvd_iff.mp hf0
  | succ j =>
    have := h2 j (by omega)
    rw [coeff_derivative] at this
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exfalso
      have hne : ((j + 1 : ℕ) : A) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      apply hne
      push_cast
      exact h

end PartA

section PartB
open Polynomial

open Classical
variable {σ : Type*}

/-- scaling homomorphism X_l ↦ C(X_l) * T -/
noncomputable def psi : MvPolynomial σ ℂ →ₐ[ℂ] (MvPolynomial σ ℂ)[X] :=
  MvPolynomial.aeval (fun l => C (MvPolynomial.X l) * X)

lemma psi_monomial (t : σ →₀ ℕ) (c : ℂ) :
    psi (MvPolynomial.monomial t c) = C (MvPolynomial.monomial t c) * X ^ (t.sum fun _ e => e) := by
  unfold psi
  rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq]
  simp only [mul_pow, Finsupp.prod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.sum]
  rw [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, map_mul, map_prod]
  simp only [map_pow]
  ring

lemma coeff_psi (F : MvPolynomial σ ℂ) (s : σ →₀ ℕ) (j : ℕ) :
    MvPolynomial.coeff s ((psi F).coeff j) =
      if (s.sum fun _ e => e) = j then MvPolynomial.coeff s F else 0 := by
  induction F using MvPolynomial.induction_on' with
  | monomial t c =>
    rw [psi_monomial, coeff_C_mul_X_pow, MvPolynomial.coeff_monomial]
    by_cases hts : t = s
    · subst hts; by_cases h : j = t.sum fun _ e => e
      · simp [h, MvPolynomial.coeff_monomial]
      · simp [h, Ne.symm h]
    · by_cases h : j = t.sum fun _ e => e
      · simp [h, hts, MvPolynomial.coeff_monomial]
      · simp [h, hts]
  | add p q hp hq =>
    rw [map_add, coeff_add, MvPolynomial.coeff_add, hp, hq, MvPolynomial.coeff_add]
    split_ifs <;> simp

lemma X_dvd_psi (u : MvPolynomial σ ℂ) (hu : MvPolynomial.constantCoeff u = 0) : X ∣ psi u := by
  rw [X_dvd_iff]
  ext s
  rw [coeff_psi, MvPolynomial.coeff_zero]
  split_ifs with h
  · have : s = 0 := by
      ext l
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      by_contra hl
      have hmem : l ∈ s.support := Finsupp.mem_support_iff.mpr hl
      have := Finset.single_le_sum (f := fun i => s i) (fun _ _ => Nat.zero_le _) hmem
      simp only [Finsupp.sum] at h
      omega
    subst this
    rw [← MvPolynomial.constantCoeff_eq]; exact hu
  · rfl

/-- restriction homomorphism: keep variables l with `p l`, kill the others. -/
noncomputable def rho (p : σ → Prop) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  MvPolynomial.aeval (fun l => if p l then MvPolynomial.X l else 0)

lemma rho_monomial (p : σ → Prop) (t : σ →₀ ℕ) (c : ℂ) :
    rho p (MvPolynomial.monomial t c) =
      if (∀ l, t l ≠ 0 → p l) then MvPolynomial.monomial t c else 0 := by
  unfold rho
  rw [MvPolynomial.aeval_monomial]
  split_ifs with h
  · rw [MvPolynomial.monomial_eq, MvPolynomial.algebraMap_eq]
    congr 1
    unfold Finsupp.prod
    refine Finset.prod_congr rfl (fun l hl => ?_)
    simp only [if_pos (h l (Finsupp.mem_support_iff.mp hl))]
  · push Not at h
    obtain ⟨l, hl, hpl⟩ := h
    rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hl), mul_zero]
    rw [if_neg hpl, zero_pow hl]

lemma coeff_rho (p : σ → Prop) (F : MvPolynomial σ ℂ) (s : σ →₀ ℕ) :
    MvPolynomial.coeff s (rho p F) = if (∀ l, s l ≠ 0 → p l) then MvPolynomial.coeff s F else 0 := by
  induction F using MvPolynomial.induction_on' with
  | monomial t c =>
    rw [rho_monomial]
    by_cases hts : t = s
    · subst hts; split_ifs <;> simp
    · split_ifs <;> simp [MvPolynomial.coeff_monomial, hts]
  | add a b ha hb =>
    rw [map_add, MvPolynomial.coeff_add, ha, hb, MvPolynomial.coeff_add]
    split_ifs <;> simp

lemma eval_rho (p : σ → Prop) (F : MvPolynomial σ ℂ) (y : σ → ℂ) :
    MvPolynomial.eval y (rho p F) = MvPolynomial.eval (fun l => if p l then y l else 0) F := by
  have e1 : MvPolynomial.eval y (rho p F) = MvPolynomial.aeval y (rho p F) := rfl
  have e2 : ∀ z : σ → ℂ, MvPolynomial.eval z F = MvPolynomial.aeval z F := fun z => rfl
  rw [e1, e2]
  unfold rho
  have h := MvPolynomial.comp_aeval (R := ℂ)
    (fun l => if p l then MvPolynomial.X l else (0 : MvPolynomial σ ℂ)) (MvPolynomial.aeval y)
  have h2 := congrArg (fun φ : MvPolynomial σ ℂ →ₐ[ℂ] ℂ => φ F) h
  simp only [AlgHom.comp_apply] at h2
  rw [h2]
  congr 2
  funext l
  split_ifs <;> simp

end PartB
end TSUPaux

open LeeYangGap.SpectralGap

namespace TSUPaux

open Classical

abbrev Path (n M : ℕ) := Fin M → Config n

def mono {n M : ℕ} (w : LayerVariables n M) (x : Path n M) : ℂ :=
  ∏ m : Fin M, ∏ i : Fin n, w (i, m) ^ (x m i).val

def cw {n M : ℕ} (Q : QOp n) (x : Path n M) : ℂ := ∏ m : Fin M, Q (x m) (x (nextLayer m))

def Zf {n M : ℕ} (Q : QOp n) (w : LayerVariables n M) : ℂ := ∑ x : Path n M, cw Q x * mono w x

lemma eval_P {n : ℕ} (B : System n) (β : ℝ) (M : ℕ) (w : LayerVariables n M) :
    MvPolynomial.eval w (partitionPolynomial B β M) =
      Zf ((layerL B (stepSize β M))ᴴ * layerL B (stepSize β M)) w := by
  unfold partitionPolynomial Zf
  simp [cw, mono, Finset.prod_mul_distrib]

def swp {n M : ℕ} (S : Finset (Fin M)) (p : Path n M × Path n M) : Path n M × Path n M :=
  (fun m => if m ∈ S then p.2 m else p.1 m, fun m => if m ∈ S then p.1 m else p.2 m)

lemma swp_swp {n M : ℕ} (S : Finset (Fin M)) (p : Path n M × Path n M) : swp S (swp S p) = p := by
  obtain ⟨x, x'⟩ := p
  simp only [swp, Prod.mk.injEq]
  constructor <;> funext m <;> by_cases h : m ∈ S <;> simp [h]

def swpEquiv {n M : ℕ} (S : Finset (Fin M)) : (Path n M × Path n M) ≃ (Path n M × Path n M) :=
  ⟨swp S, swp S, swp_swp S, swp_swp S⟩

lemma mono_zero {n M : ℕ} (w : LayerVariables n M) (m : Fin M) (hw : ∀ i, w (i, m) = 0)
    (x : Path n M) (hx : x m ≠ 0) : mono w x = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hv : (x m i).val ≠ 0 := by
    intro h; apply hi; exact Fin.ext h
  unfold mono
  refine Finset.prod_eq_zero (Finset.mem_univ m) (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
  rw [hw i, zero_pow hv]

lemma exch {n M : ℕ} (Q : QOp n) (S D : Finset (Fin M))
    (hb : ∀ m : Fin M, (m ∈ S ↔ nextLayer m ∈ S) ∨ m ∈ D ∨ nextLayer m ∈ D)
    (y y' : LayerVariables n M) (hy : ∀ i, ∀ m ∈ D, y (i, m) = 0) (hy' : ∀ i, ∀ m ∈ D, y' (i, m) = 0) :
    Zf Q y * Zf Q y' =
      Zf Q (fun l => if l.2 ∈ S then y' l else y l) * Zf Q (fun l => if l.2 ∈ S then y l else y' l) := by
  unfold Zf
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (swpEquiv S) _ _ (fun p => ?_)
  obtain ⟨x, x'⟩ := p
  simp only [swpEquiv, Equiv.coe_fn_mk, swp]
  by_cases hz : ∀ m ∈ D, x m = 0 ∧ x' m = 0
  · have hcw : cw Q x * cw Q x' = cw Q (fun m => if m ∈ S then x' m else x m) *
        cw Q (fun m => if m ∈ S then x m else x' m) := by
      unfold cw
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun m _ => ?_)
      rcases hb m with h | h | h
      · by_cases h1 : m ∈ S
        · have h2 : nextLayer m ∈ S := h.mp h1
          simp [h1, h2]; ring
        · have h2 : nextLayer m ∉ S := fun h' => h1 (h.mpr h')
          simp [h1, h2]
      · have hxm : x m = x' m := by rw [(hz m h).1, (hz m h).2]
        by_cases h1 : m ∈ S <;> by_cases h2 : nextLayer m ∈ S <;> simp [h1, h2, hxm] <;> ring
      · have hxm : x (nextLayer m) = x' (nextLayer m) := by rw [(hz _ h).1, (hz _ h).2]
        by_cases h1 : m ∈ S <;> by_cases h2 : nextLayer m ∈ S <;> simp [h1, h2, hxm] <;> ring
    have hmono : mono y x * mono y' x' =
        mono (fun l => if l.2 ∈ S then y' l else y l) (fun m => if m ∈ S then x' m else x m) *
        mono (fun l => if l.2 ∈ S then y l else y' l) (fun m => if m ∈ S then x m else x' m) := by
      unfold mono
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun m _ => ?_)
      by_cases h1 : m ∈ S
      · simp [h1]; ring
      · simp [h1]
    linear_combination (mono y x * mono y' x') * hcw +
      (cw Q (fun m => if m ∈ S then x' m else x m) * cw Q (fun m => if m ∈ S then x m else x' m)) * hmono
  · push Not at hz
    obtain ⟨m, hmD, hm⟩ := hz
    by_cases hxm : x m = 0
    · have hx' : x' m ≠ 0 := hm hxm
      rw [mono_zero y' m (fun i => hy' i m hmD) x' hx']
      by_cases h1 : m ∈ S
      · rw [mono_zero (fun l => if l.2 ∈ S then y' l else y l) m (fun i => by simp [h1, hy' i m hmD])
          (fun m => if m ∈ S then x' m else x m) (by simp [h1, hx'])]; ring
      · rw [mono_zero (fun l => if l.2 ∈ S then y l else y' l) m (fun i => by simp [h1, hy' i m hmD])
          (fun m => if m ∈ S then x m else x' m) (by simp [h1, hx'])]; ring
    · rw [mono_zero y m (fun i => hy i m hmD) x hxm]
      by_cases h1 : m ∈ S
      · rw [mono_zero (fun l => if l.2 ∈ S then y l else y' l) m (fun i => by simp [h1, hy i m hmD])
          (fun m => if m ∈ S then x m else x' m) (by simp [h1, hxm])]; ring
      · rw [mono_zero (fun l => if l.2 ∈ S then y' l else y l) m (fun i => by simp [h1, hy i m hmD])
          (fun m => if m ∈ S then x' m else x m) (by simp [h1, hxm])]; ring

end TSUPaux

namespace TSUPaux
open Classical

lemma coeff_Lg_split {σ : Type*} (d : ℕ) (s : σ →₀ ℕ) (hs : (s.sum fun _ e => e) = d)
    (u v : MvPolynomial σ ℂ) (hu : MvPolynomial.constantCoeff u = 0) (hv : MvPolynomial.constantCoeff v = 0)
    (hu0 : MvPolynomial.coeff s (Lg d u) = 0) (hv0 : MvPolynomial.coeff s (Lg d v) = 0) :
    MvPolynomial.coeff s (Lg d (u + v + u * v)) = 0 := by
  have hdiv := trunc_log d (psi u) (psi v) (X_dvd_psi u hu) (X_dvd_psi v hv)
  have hE : psi (Lg d (u + v + u * v) - Lg d u - Lg d v) =
      Lg d (psi u + psi v + psi u * psi v) - Lg d (psi u) - Lg d (psi v) := by
    simp only [map_sub, Lg_map, map_add, map_mul]
  have hc : (psi (Lg d (u + v + u * v) - Lg d u - Lg d v)).coeff d = 0 := by
    rw [hE]; exact (Polynomial.X_pow_dvd_iff.mp hdiv) d (by omega)
  have h := coeff_psi (Lg d (u + v + u * v) - Lg d u - Lg d v) s d
  rw [if_pos hs, hc, MvPolynomial.coeff_zero, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, hu0, hv0] at h
  linear_combination -h

lemma rho_C {σ : Type*} (p : σ → Prop) (c : ℂ) : rho p (MvPolynomial.C c) = MvPolynomial.C c := by
  unfold rho; rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]

lemma card_count {n M : ℕ} (q : Location n M → ℕ) (F : Finset (Fin M))
    (hF : ∀ m ∈ F, ∃ i, q (i, m) ≠ 0) : F.card ≤ ∑ l, q l := by
  have hsum : ∑ l, q l = ∑ m : Fin M, ∑ i : Fin n, q (i, m) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [hsum, Finset.card_eq_sum_ones]
  calc ∑ m ∈ F, 1 ≤ ∑ m ∈ F, ∑ i : Fin n, q (i, m) := by
        refine Finset.sum_le_sum (fun m hm => ?_)
        obtain ⟨i, hi⟩ := hF m hm
        exact le_trans (Nat.one_le_iff_ne_zero.mpr hi)
          (Finset.single_le_sum (f := fun i => q (i, m)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) (fun _ _ _ => Nat.zero_le _)

lemma card_filter_fin {M : ℕ} (P : ℕ → Prop) [DecidablePred P] (T : Finset ℕ) (hT : ∀ j ∈ T, j < M ∧ P j) :
    T.card ≤ (Finset.univ.filter (fun m : Fin M => P m.val)).card := by
  rw [← Finset.card_map Fin.valEmbedding]
  refine Finset.card_le_card (fun j hj => ?_)
  obtain ⟨hjM, hPj⟩ := hT j hj
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
  exact ⟨⟨j, hjM⟩, hPj, rfl⟩

lemma dead_layers {n M : ℕ} (k : ℕ) (hkM : k < M) (hk : 1 ≤ k) (q : Location n M → ℕ)
    (i0 : Fin n) (m0 : Fin M) (hm0 : m0.val = 0) (hq0 : 1 ≤ q (i0, m0))
    (ik : Fin n) (mk : Fin M) (hmk : mk.val = k) (hqk : 1 ≤ q (ik, mk))
    (hd1 : ∑ l, q l ≤ k) (hd2 : ∑ l, q l ≤ M - k) :
    ∃ m1 m2 : Fin M, 0 < m1.val ∧ m1.val < k ∧ k < m2.val ∧ (∀ i, q (i, m1) = 0) ∧ (∀ i, q (i, m2) = 0) := by
  have hdead : ∀ F : Finset (Fin M), (∑ l, q l) < F.card → ∃ m ∈ F, ∀ i, q (i, m) = 0 := by
    intro F hF
    by_contra h
    push Not at h
    exact absurd (card_count q F h) (by omega)
  obtain ⟨m1, hm1F, hm1⟩ := hdead (Finset.univ.filter (fun m : Fin M => m.val ≤ k)) (by
    have := card_filter_fin (M := M) (fun j => j ≤ k) (Finset.range (k + 1))
      (fun j hj => by simp only [Finset.mem_range] at hj; omega)
    refine lt_of_lt_of_le ?_ this
    simp only [Finset.card_range]
    omega)
  obtain ⟨m2, hm2F, hm2⟩ := hdead (Finset.univ.filter (fun m : Fin M => k ≤ m.val ∨ m.val = 0)) (by
    have := card_filter_fin (M := M) (fun j => k ≤ j ∨ j = 0) (insert 0 (Finset.Ico k M))
      (fun j hj => by simp only [Finset.mem_insert, Finset.mem_Ico] at hj; omega)
    refine lt_of_lt_of_le ?_ this
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_Ico]; omega), Nat.card_Ico]
    omega)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm1F hm2F
  have h10 : m1 ≠ m0 := fun h => by subst h; rw [hm1 i0] at hq0; omega
  have h1k : m1 ≠ mk := fun h => by subst h; rw [hm1 ik] at hqk; omega
  have h20 : m2 ≠ m0 := fun h => by subst h; rw [hm2 i0] at hq0; omega
  have h2k : m2 ≠ mk := fun h => by subst h; rw [hm2 ik] at hqk; omega
  rw [Ne, Fin.ext_iff] at h10 h1k h20 h2k
  exact ⟨m1, m2, by omega, by omega, by omega, hm1, hm2⟩

lemma vanish {n : ℕ} (B : System n) (β : ℝ) (M : ℕ) (k : ℕ) (hkM : k < M)
    (q : Location n M → ℕ)
    (h0 : ∃ i : Fin n, ∃ m : Fin M, m.val = 0 ∧ 1 ≤ q (i,m))
    (hkq : ∃ i : Fin n, ∃ m : Fin M, m.val = k ∧ 1 ≤ q (i,m))
    (hd1 : ∑ l, q l ≤ k) (hd2 : ∑ l, q l ≤ M - k) :
    logCoefficient B β M q = 0 := by
  obtain ⟨i0, m0, hm0, hq0⟩ := h0
  obtain ⟨ik, mk, hmk, hqk⟩ := hkq
  have hqle : q (i0, m0) ≤ ∑ l, q l := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have hk : 1 ≤ k := by omega
  obtain ⟨m1, m2, hm1a, hm1b, hm2a, hq1, hq2⟩ :=
    dead_layers k hkM hk q i0 m0 hm0 hq0 ik mk hmk hqk hd1 hd2
  have hm2M := m2.isLt
  set d := ∑ l, q l with hd
  have hd0 : d ≠ 0 := by omega
  set qq : Location n M →₀ ℕ := Finsupp.equivFunOnFinite.symm q with hqq
  have hqq_apply : ∀ l, qq l = q l := fun l => by simp [hqq]
  have hqqd : (qq.sum fun _ e => e) = d := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp [hqq_apply, hd]
  set P := partitionPolynomial B β M with hP
  set P0 := MvPolynomial.eval (fun _ => (0 : ℂ)) P with hP0
  set R := MvPolynomial.C P0⁻¹ * P - 1 with hR
  have hLC : logCoefficient B β M q = MvPolynomial.coeff qq (Lg d R) := by
    unfold logCoefficient
    dsimp only
    rw [if_neg hd0]
    simp [Lg, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul, hP, hP0, hR, hqq, hd]
  rw [hLC]
  have hqq0 : qq ≠ 0 := by
    intro h; have := hqq_apply (i0, m0); rw [h] at this; simp at this; omega
  by_cases hP0z : P0 = 0
  · have hRm : R = -1 := by rw [hR, hP0z]; simp
    rw [hRm]
    have hφ := Lg_map (Algebra.ofId ℂ (MvPolynomial (Location n M) ℂ)) d (-1 : ℂ)
    rw [map_neg, map_one] at hφ
    rw [← hφ, Algebra.ofId_apply, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C, if_neg (Ne.symm hqq0)]
  -- main case
  set S : Finset (Fin M) := Finset.univ.filter (fun m => m1.val < m.val ∧ m.val < m2.val) with hS
  set D : Finset (Fin M) := Finset.univ.filter (fun m => m = m1 ∨ m = m2) with hD
  have hb : ∀ m : Fin M, (m ∈ S ↔ nextLayer m ∈ S) ∨ m ∈ D ∨ nextLayer m ∈ D := by
    intro m
    have hv : (nextLayer m).val = (m.val + 1) % M := rfl
    have hmM := m.isLt
    have hnv : (nextLayer m).val = if m.val + 1 = M then 0 else m.val + 1 := by
      rw [hv]; split_ifs with h
      · rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    simp only [hS, hD, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    split_ifs at hnv with h <;> omega
  have hSD : ∀ m, m ∈ S → m ∉ D := by
    intro m hmS hmD
    simp only [hS, hD, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff] at hmS hmD
    omega
  let pT : Location n M → Prop := fun l => l.2 ∉ D
  let p1 : Location n M → Prop := fun l => l.2 ∉ S ∧ l.2 ∉ D
  let p2 : Location n M → Prop := fun l => l.2 ∈ S
  have hfac : MvPolynomial.C P0 * rho pT P = rho p2 P * rho p1 P := by
    apply MvPolynomial.funext
    intro y
    simp only [map_mul, MvPolynomial.eval_C, eval_rho]
    rw [hP0, hP, eval_P, eval_P, eval_P, eval_P]
    have hex := exch ((layerL B (stepSize β M))ᴴ * layerL B (stepSize β M)) S D hb (fun _ => (0 : ℂ)) (fun l => if pT l then y l else 0)
      (fun _ _ _ => rfl) (fun i m hm => by simp [pT, hm])
    convert hex using 3
    all_goals
      funext l
      by_cases h1 : l.2 ∈ S
      · simp [pT, p1, p2, h1, hSD _ h1]
      · simp [pT, p1, p2, h1]
  set u := rho p1 R with hu
  set v := rho p2 R with hv
  have hinv : MvPolynomial.C P0⁻¹ * MvPolynomial.C P0 = (1 : MvPolynomial (Location n M) ℂ) := by
    rw [← MvPolynomial.C_mul, inv_mul_cancel₀ hP0z, MvPolynomial.C_1]
  have hrho : ∀ p : Location n M → Prop, rho p R = MvPolynomial.C P0⁻¹ * rho p P - 1 := by
    intro p
    rw [hR, map_sub, map_mul, map_one, rho_C]
  have hw : rho pT R = u + v + u * v := by
    rw [hu, hv, hrho, hrho, hrho]
    linear_combination (MvPolynomial.C P0⁻¹) ^ 2 * hfac - MvPolynomial.C P0⁻¹ * rho pT P * hinv
  have hcR : MvPolynomial.constantCoeff R = 0 := by
    have h1 : MvPolynomial.constantCoeff P = P0 := by
      rw [hP0, ← MvPolynomial.eval_zero]; rfl
    rw [hR, map_sub, map_mul, MvPolynomial.constantCoeff_C, h1, map_one, inv_mul_cancel₀ hP0z, sub_self]
  have hcrho : ∀ p : Location n M → Prop, MvPolynomial.constantCoeff (rho p R) = 0 := by
    intro p
    rw [MvPolynomial.constantCoeff_eq, coeff_rho]
    rw [if_pos (by intro l hl; simp at hl), ← MvPolynomial.constantCoeff_eq, hcR]
  have hsupp : ∀ l, qq l ≠ 0 → pT l := by
    intro l hl hlD
    rw [hqq_apply] at hl
    simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and] at hlD
    rcases hlD with h | h
    · apply hl; rw [show l = (l.1, m1) from Prod.ext rfl h]; exact hq1 _
    · apply hl; rw [show l = (l.1, m2) from Prod.ext rfl h]; exact hq2 _
  have hmkS : mk ∈ S := by
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hm0S : m0 ∉ S := by
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hu0 : MvPolynomial.coeff qq (Lg d u) = 0 := by
    rw [hu, ← Lg_map, coeff_rho, if_neg]
    intro h
    have := h (ik, mk) (by rw [hqq_apply]; omega)
    exact this.1 hmkS
  have hv0 : MvPolynomial.coeff qq (Lg d v) = 0 := by
    rw [hv, ← Lg_map, coeff_rho, if_neg]
    intro h
    exact hm0S (h (i0, m0) (by rw [hqq_apply]; omega))
  have hmain : MvPolynomial.coeff qq (Lg d R) = MvPolynomial.coeff qq (Lg d (rho pT R)) := by
    rw [← Lg_map, coeff_rho, if_pos hsupp]
  rw [hmain, hw]
  exact coeff_Lg_split d qq hqqd u v (hcrho p1) (hcrho p2) hu0 hv0

end TSUPaux

theorem solution {n : ℕ} (hn : 0 < n) (B : System n) (hLY : IsLeeYang B)
    (β : ℝ) (hβ : 0 < β) (M : ℕ) (hM : 1 ≤ M) (k : ℕ) (hkM : k < M)
    (q : Location n M → ℕ) (ha : logCoefficient B β M q ≠ 0)
    (h0 : ∃ i : Fin n, ∃ m : Fin M, m.val = 0 ∧ 1 ≤ q (i,m))
    (hkq : ∃ i : Fin n, ∃ m : Fin M, m.val = k ∧ 1 ≤ q (i,m)) :
    layerDistance M k ≤ ∑ l, q l := by
  by_contra hlt
  push Not at hlt
  unfold layerDistance at hlt
  exact ha (TSUPaux.vanish B β M k hkM q h0 hkq (by omega) (by omega))
