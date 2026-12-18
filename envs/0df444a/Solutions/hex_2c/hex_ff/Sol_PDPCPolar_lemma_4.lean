-- Prove2me | solution 1 for PDPCPolar.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:57:01.10097+00:00
-- url     : https://prove2.me/submissions/f7e0bbaa-613b-463c-85b5-13024f94f501

import Mathlib
import Definitions.hex_2f.hex_e3.Def_PDPCPolar_Basic
import Definitions.hex_c6.hex_d4.Def_PDPCPolar_PDPC
import Definitions.hex_b5.hex_f9.Def_PDPCPolar_EACSS
import Definitions.hex_97.hex_c2.Def_PDPCPolar_LOCC

open Matrix
open scoped ComplexOrder

open PDPCPolar

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace L4

variable {d : ℕ} [hd : Fact d.Prime]

lemma prim : IsPrimitiveRoot (omega d) d := by
  unfold omega
  exact Complex.isPrimitiveRoot_exp d hd.out.ne_zero

lemma omega_pow_mod (n : ℕ) : omega d ^ (n % d) = omega d ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n d]
  rw [pow_add, pow_mul, prim.pow_eq_one, one_pow, mul_one]

lemma omegaPow_add (x y : ZMod d) : omegaPow (x + y) = omegaPow x * omegaPow y := by
  have : NeZero d := ⟨hd.out.ne_zero⟩
  unfold omegaPow
  rw [ZMod.val_add, omega_pow_mod, pow_add]

lemma omegaPow_zero : omegaPow (0 : ZMod d) = 1 := by
  unfold omegaPow; simp

lemma omegaPow_neg (x : ZMod d) : omegaPow (-x) * omegaPow x = 1 := by
  rw [← omegaPow_add, neg_add_cancel, omegaPow_zero]

lemma omegaPow_norm (x : ZMod d) : ‖omegaPow x‖ = 1 := by
  unfold omegaPow
  rw [norm_pow, prim.norm'_eq_one hd.out.ne_zero, one_pow]

lemma omegaPow_star (x : ZMod d) : star (omegaPow x) = omegaPow (-x) := by
  have h1 := omegaPow_neg x
  have h2 : star (omegaPow x) * omegaPow x = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    have := omegaPow_norm x
    rw [Complex.normSq_eq_norm_sq, this]; simp
  have hne : omegaPow x ≠ 0 := by
    intro h; have := omegaPow_norm x; rw [h, norm_zero] at this; exact zero_ne_one this
  exact mul_right_cancel₀ hne (h2.trans h1.symm)

lemma charsum (k : ZMod d) : ∑ x : ZMod d, omegaPow (x * k) = if k = 0 then (d : ℂ) else 0 := by
  have : NeZero d := ⟨hd.out.ne_zero⟩
  by_cases hk : k = 0
  · subst hk
    simp [omegaPow_zero, ZMod.card]
  · rw [if_neg hk]
    rw [Fintype.sum_equiv (Equiv.mulRight₀ k hk) (fun x => omegaPow (x * k)) (fun y => omegaPow y)
      (fun x => rfl)]
    unfold omegaPow
    have h : ∑ y : ZMod d, omega d ^ y.val = ∑ n ∈ Finset.range d, omega d ^ n := by
      apply Finset.sum_nbij' (fun (y : ZMod d) => (y.val : ℕ)) (fun (n : ℕ) => (n : ZMod d))
      · intro y _; simp [ZMod.val_lt]
      · intro n _; simp
      · intro y _; simp [ZMod.natCast_zmod_val]
      · intro n hn
        simp only [Finset.mem_coe, Finset.mem_range] at hn
        exact ZMod.val_cast_of_lt hn
      · intro y _; rfl
    rw [h]
    exact prim.geom_sum_eq_zero hd.out.one_lt

lemma omegaPow_sum {ι : Type} (s : Finset ι) (f : ι → ZMod d) :
    omegaPow (∑ j ∈ s, f j) = ∏ j ∈ s, omegaPow (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [omegaPow_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, omegaPow_add, ih]

lemma dC_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.out.ne_zero

lemma sqrtinv_star : star ((Real.sqrt d)⁻¹ : ℂ) = ((Real.sqrt d)⁻¹ : ℂ) := by
  simp [Complex.star_def]

lemma sqrtinv_sq : ((Real.sqrt d)⁻¹ : ℂ) * ((Real.sqrt d)⁻¹ : ℂ) = ((d : ℂ))⁻¹ := by
  have h0 : (0:ℝ) ≤ (d:ℝ) := Nat.cast_nonneg d
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt h0]
  push_cast; rfl

lemma fourier_orth (a b : ZMod d) :
    ∑ x : ZMod d, fourier d x a * star (fourier d x b) = if a = b then 1 else 0 := by
  have hterm : ∀ x : ZMod d, fourier d x a * star (fourier d x b) =
      ((d : ℂ))⁻¹ * omegaPow (x * (a - b)) := by
    intro x
    simp only [PDPCPolar.fourier, star_mul', omegaPow_star, sqrtinv_star]
    rw [show x * (a - b) = x * a + -(x * b) by ring, omegaPow_add, ← sqrtinv_sq]
    ring
  simp only [hterm, ← Finset.mul_sum, charsum]
  by_cases h : a = b
  · subst h; simp only [sub_self, if_true]; exact inv_mul_cancel₀ dC_ne
  · rw [if_neg (sub_ne_zero.mpr h), if_neg h, mul_zero]

lemma const_eq (n : ℕ) :
    ((Real.sqrt ((d : ℝ) ^ n))⁻¹ : ℂ) * ((Real.sqrt d)⁻¹ : ℂ) ^ n = ((d : ℂ) ^ n)⁻¹ := by
  have h0 : (0:ℝ) ≤ (d:ℝ) := Nat.cast_nonneg d
  have hs : Real.sqrt ((d : ℝ) ^ n) = (Real.sqrt d) ^ n := by
    rw [show ((d:ℝ) ^ n) = ((Real.sqrt d) ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt h0]]
    exact Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) n)
  rw [hs]
  push_cast
  rw [← inv_pow, ← mul_pow, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt h0]
  push_cast; rw [inv_pow]

section Site

variable {m : ℕ}

def piOp (M : Fin m → Matrix (ZMod d) (ZMod d) ℂ) : Matrix (Fin m → ZMod d) (Fin m → ZMod d) ℂ :=
  fun y a => ∏ t, M t (y t) (a t)

lemma siteOp_eq_piOp (S : Fin m → Prop) [DecidablePred S] (U : Matrix (ZMod d) (ZMod d) ℂ) :
    siteOp S U = piOp (fun t => if S t then U else 1) := by
  ext y a
  unfold siteOp piOp
  refine Finset.prod_congr rfl fun t _ => ?_
  by_cases h : S t
  · simp [h]
  · simp [h, Matrix.one_apply]

lemma piOp_mul (M N : Fin m → Matrix (ZMod d) (ZMod d) ℂ) :
    piOp M * piOp N = piOp (fun t => M t * N t) := by
  ext y a
  simp only [Matrix.mul_apply, piOp]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_mul_distrib]

lemma siteOp_ext (S T : Fin m → Prop) [DecidablePred S] [DecidablePred T]
    (h : ∀ t, S t ↔ T t) (U : Matrix (ZMod d) (ZMod d) ℂ) : siteOp S U = siteOp T U := by
  ext y a
  unfold siteOp
  refine Finset.prod_congr rfl fun t _ => ?_
  by_cases hS : S t
  · have hT := (h t).1 hS
    simp [hS, hT]
  · have hT : ¬ T t := fun hT => hS ((h t).2 hT)
    simp [hS, hT]

lemma siteOp_apply' (S : Fin m → Prop) [DecidablePred S] (U : Matrix (ZMod d) (ZMod d) ℂ)
    (y a : Fin m → ZMod d) :
    siteOp S U y a = if (∀ t, ¬ S t → a t = y t) then ∏ t : {t // S t}, U (y t.1) (a t.1) else 0 := by
  unfold siteOp
  split_ifs with h
  · rw [← Finset.prod_subtype (Finset.univ.filter S) (by simp) (fun t => U (y t) (a t)),
      Finset.prod_filter]
    refine Finset.prod_congr rfl fun t _ => ?_
    by_cases hS : S t
    · simp [hS]
    · simp [hS, h t hS]
  · push Not at h
    obtain ⟨t, hS, ht⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by rw [if_neg hS, if_neg (Ne.symm ht)])

lemma siteOp_ne (S : Fin m → Prop) [DecidablePred S] (U : Matrix (ZMod d) (ZMod d) ℂ)
    (y a : Fin m → ZMod d) (h : siteOp S U y a ≠ 0) : ∀ t, ¬ S t → a t = y t := by
  rw [siteOp_apply'] at h
  by_contra hc
  exact h (if_neg hc)

lemma siteOp_sum (S : Fin m → Prop) [DecidablePred S] (U : Matrix (ZMod d) (ZMod d) ℂ)
    (y : Fin m → ZMod d) (g : (Fin m → ZMod d) → ℂ) :
    ∑ a, siteOp S U y a * g a = ∑ v : {t // S t} → ZMod d,
      (∏ t : {t // S t}, U (y t.1) (v t)) * g (fun t => if h : S t then v ⟨t, h⟩ else y t) := by
  rw [← (Equiv.piEquivPiSubtypeProd S (fun _ => ZMod d)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single (fun t => y t.1)]
  · rw [siteOp_apply', if_pos]
    · congr 1
      refine Finset.prod_congr rfl fun t _ => ?_
      simp [Equiv.piEquivPiSubtypeProd_symm_apply, t.2]
    · intro t ht
      simp [Equiv.piEquivPiSubtypeProd_symm_apply, ht]
  · intro v' _ hv'
    rw [siteOp_apply', if_neg, zero_mul]
    intro hc
    apply hv'
    funext t
    have := hc t.1 t.2
    simpa [Equiv.piEquivPiSubtypeProd_symm_apply, t.2] using this
  · simp

end Site

section Lab

variable {m : ℕ} (C : EACSSCode d m)

def lab (u : C.BarIdx → ZMod d) (w : C.CheckIdx → ZMod d) (c : C.HatIdx → ZMod d)
    (τ : C.UnderIdx → ZMod d) : Fin m → ZMod d := fun i =>
  if h1 : C.reg i = Reg.bar then u ⟨i, h1⟩ else
  if h2 : C.reg i = Reg.check then w ⟨i, h2⟩ else
  if h3 : C.reg i = Reg.hat then c ⟨i, h3⟩ else
  τ ⟨i, by cases h : C.reg i <;> simp_all⟩

variable {C}

lemma reg_cases (i : Fin m) : C.reg i = Reg.bar ∨ C.reg i = Reg.check ∨ C.reg i = Reg.hat ∨
    C.reg i = Reg.under := by
  cases C.reg i <;> simp

lemma lab_bar (u w c τ) (i : C.BarIdx) : lab C u w c τ i.1 = u i := by
  simp [lab, i.2]

lemma lab_check (u w c τ) (i : C.CheckIdx) : lab C u w c τ i.1 = w i := by
  simp [lab, i.2]

lemma lab_hat (u w c τ) (i : C.HatIdx) : lab C u w c τ i.1 = c i := by
  simp [lab, i.2]

lemma lab_under (u w c τ) (i : C.UnderIdx) : lab C u w c τ i.1 = τ i := by
  simp [lab, i.2]

lemma upd_hat (u w c τ) (v : C.HatIdx → ZMod d) :
    (fun t => if h : C.reg t = Reg.hat then v ⟨t, h⟩ else lab C u w c τ t) = lab C u w v τ := by
  funext t
  by_cases h : C.reg t = Reg.hat
  · simp [h, lab]
  · simp [lab, h]

lemma upd_under (u w c τ) (v : C.UnderIdx → ZMod d) :
    (fun t => if h : C.reg t = Reg.under then v ⟨t, h⟩ else lab C u w c τ t) = lab C u w c v := by
  funext t
  by_cases h : C.reg t = Reg.under
  · simp [h, lab]
  · simp only [dif_neg h]
    rcases reg_cases (C := C) t with hr | hr | hr | hr
    · simp [lab, hr]
    · simp [lab, hr]
    · simp [lab, hr]
    · exact absurd hr h

lemma upd_bar (u w c τ) (v : C.BarIdx → ZMod d) :
    (fun t => if h : C.reg t = Reg.bar then v ⟨t, h⟩ else lab C u w c τ t) = lab C v w c τ := by
  funext t
  by_cases h : C.reg t = Reg.bar
  · simp [h, lab]
  · simp [lab, h]

lemma synZ_eq (u w c τ) (z : Fin m → ZMod d)
    (hz : ∀ t, ¬ C.reg t = Reg.hat → z t = lab C u w c τ t) (s t' : C.UnderIdx → ZMod d) :
    C.synZ z = C.bobSynZ (w, c, s, t') τ := by
  funext i
  simp only [EACSSCode.synZ, EACSSCode.bobSynZ]
  rcases i with ⟨i, hi⟩
  rcases hi with hi | hi
  · rw [hz i (by simp [hi]), dif_pos hi]
    exact lab_check u w c τ ⟨i, hi⟩
  · have hnc : ¬ C.reg i = Reg.check := by simp [hi]
    rw [hz i (by simp [hi]), dif_neg hnc]
    exact lab_under u w c τ ⟨i, hi⟩

lemma synX_lab (u w c τ) (s t' : C.UnderIdx → ZMod d) :
    C.synX (lab C u w c τ) = C.bobSynX (w, c, s, t') τ := by
  funext i
  simp only [EACSSCode.synX, EACSSCode.bobSynX]
  rcases i with ⟨i, hi⟩
  rcases hi with hi | hi
  · rw [dif_pos hi]
    exact lab_hat u w c τ ⟨i, hi⟩
  · have hnc : ¬ C.reg i = Reg.hat := by simp [hi]
    rw [dif_neg hnc]
    exact lab_under u w c τ ⟨i, hi⟩

variable (C)

def restOf (x : (C.CheckIdx → ZMod d) × (C.HatIdx → ZMod d) × (C.UnderIdx → ZMod d)) :
    C.RestIdx → ZMod d := fun i => lab C (fun _ => 0) x.1 x.2.1 x.2.2 i.1

def restTo (w' : C.RestIdx → ZMod d) :
    (C.CheckIdx → ZMod d) × (C.HatIdx → ZMod d) × (C.UnderIdx → ZMod d) :=
  (fun i => w' ⟨i.1, by simp [i.2]⟩, fun i => w' ⟨i.1, by simp [i.2]⟩,
    fun i => w' ⟨i.1, by simp [i.2]⟩)

def restEquiv : ((C.CheckIdx → ZMod d) × (C.HatIdx → ZMod d) × (C.UnderIdx → ZMod d)) ≃
    (C.RestIdx → ZMod d) where
  toFun := restOf C
  invFun := restTo C
  left_inv x := by
    rcases x with ⟨w, c, τ⟩
    simp only [restTo, restOf]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i; change lab C (fun _ => 0) w c τ i.1 = w i; exact lab_check _ w c τ i
    · funext i; change lab C (fun _ => 0) w c τ i.1 = c i; exact lab_hat _ w c τ i
    · funext i; change lab C (fun _ => 0) w c τ i.1 = τ i; exact lab_under _ w c τ i
  right_inv w' := by
    funext i
    rcases i with ⟨i, hi⟩
    simp only [restTo, restOf]
    rcases reg_cases (C := C) i with hr | hr | hr | hr
    · exact absurd hr hi
    · simp [lab, hr]
    · simp [lab, hr]
    · simp [lab, hr]

lemma merge_restOf (u : C.BarIdx → ZMod d) (x) :
    C.merge u (restOf C x) = lab C u x.1 x.2.1 x.2.2 := by
  funext i
  simp only [EACSSCode.merge, restOf]
  by_cases h : C.reg i = Reg.bar
  · rw [dif_pos h]; exact (lab_bar u _ _ _ ⟨i, h⟩).symm
  · rw [dif_neg h]; simp [lab, h]

lemma sum_rest (u u' : C.BarIdx → ZMod d) (f g : (Fin m → ZMod d) → ℂ) :
    ∑ w' : C.RestIdx → ZMod d, f (C.merge u w') * g (C.merge u' w') =
      ∑ w, ∑ c, ∑ τ, f (lab C u w c τ) * g (lab C u' w c τ) := by
  rw [← Equiv.sum_comp (restEquiv C)]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun τ _ => ?_
  show f (C.merge u (restOf C (w, c, τ))) * g (C.merge u' (restOf C (w, c, τ))) = _
  rw [merge_restOf, merge_restOf]

end Lab

section Claims

variable {m : ℕ} (C : EACSSCode d m)
variable {β E : Type} [Fintype β] [DecidableEq β] [Fintype E] [DecidableEq E]

lemma alice_eq (σ : ZMod d × β × E → ℂ) (μ : C.Msg) (u : C.BarIdx → ZMod d) (b : Fin m → β)
    (e : Fin m → E) (τ' : C.UnderIdx → ZMod d) :
    loccAlice C σ μ (u, b, e, τ') = ((d : ℂ) ^ C.ell)⁻¹ *
      ∑ z, siteOp (fun t => C.reg t = Reg.hat) (fourier d)ᴴ (lab C u μ.1 μ.2.1 τ') z *
        psi1 C σ (z, b, e) := by
  obtain ⟨w, c, s, tt⟩ := μ
  unfold loccAlice
  dsimp only
  rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hQ : ∀ t, ¬ C.reg t = Reg.hat → a t = lab C u w c τ' t
  · have hP : C.toBar a = u ∧ ∀ i : C.CheckIdx, a i.1 = w i := by
      refine ⟨?_, fun i => ?_⟩
      · funext i
        rw [EACSSCode.toBar, hQ i.1 (by simp [i.2]), lab_bar]
      · rw [hQ i.1 (by simp [i.2]), lab_check]
    have hU : ∀ j : C.UnderIdx, a j.1 = τ' j := fun j => by
      rw [hQ j.1 (by simp [j.2]), lab_under]
    rw [if_pos hP, siteOp_apply', if_pos hQ]
    rw [Finset.sum_eq_single (fun j => τ' j - s j)]
    · have hM : maxEnt d C.UnderIdx ((fun j => τ' j - s j), fun j => τ' j - s j) =
          ((Real.sqrt ((d:ℝ) ^ C.ell))⁻¹ : ℂ) := by
        simp [maxEnt, EACSSCode.ell]
      have hB : ∏ j : C.UnderIdx, star (bellVec (s j) (tt j) (a j.1, τ' j - s j)) =
          ((Real.sqrt d)⁻¹ : ℂ) ^ C.ell * omegaPow (-(∑ j, tt j * τ' j)) := by
        rw [show -(∑ j, tt j * τ' j) = ∑ j, -(tt j * τ' j) by rw [Finset.sum_neg_distrib],
          omegaPow_sum]
        rw [EACSSCode.ell, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [bellVec, if_pos (by rw [hU j]), star_mul', sqrtinv_star, omegaPow_star, hU j]
      have hH : ∏ t : {t // C.reg t = Reg.hat}, (fourier d)ᴴ (lab C u w c τ' t.1) (a t.1) =
          ∏ i : C.HatIdx, star (fourier d (a i.1) (c i)) := by
        refine Finset.prod_congr rfl fun t _ => ?_
        rw [Matrix.conjTranspose_apply, lab_hat]
      rw [hM, hB, hH]
      have hc := const_eq (d := d) C.ell
      have hneg := omegaPow_neg (d := d) (∑ j, tt j * τ' j)
      linear_combination (∏ i : C.HatIdx, star (fourier d (a i.1) (c i))) *
        psi1 C σ (a, b, e) * ((Real.sqrt ((d:ℝ) ^ C.ell))⁻¹ * ((Real.sqrt d)⁻¹ : ℂ) ^ C.ell) * hneg
        + (∏ i : C.HatIdx, star (fourier d (a i.1) (c i))) * psi1 C σ (a, b, e) * hc
    · intro τ _ hτ
      simp [maxEnt, hτ]
    · simp
  · rw [siteOp_apply', if_neg hQ, zero_mul, mul_zero]
    split_ifs with hP
    · push Not at hQ
      obtain ⟨t, ht, hne⟩ := hQ
      rcases reg_cases (C := C) t with hr | hr | hr | hr
      · exact absurd ((congrFun hP.1 ⟨t, hr⟩).trans (lab_bar u w c τ' ⟨t, hr⟩).symm) hne
      · exact absurd (by rw [hP.2 ⟨t, hr⟩, lab_check u w c τ' ⟨t, hr⟩]) hne
      · exact absurd hr ht
      · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun τ _ => ?_)
        by_cases hτ : τ = fun j => τ' j - s j
        · subst hτ
          rw [Finset.prod_eq_zero (Finset.mem_univ (⟨t, hr⟩ : C.UnderIdx)), mul_zero, zero_mul]
          rw [bellVec, if_neg, star_zero]
          intro h
          apply hne
          rw [lab_under u w c τ' ⟨t, hr⟩]
          simpa using h.symm
        · simp [maxEnt, hτ]
    · rw [mul_zero]

lemma siteOp_X (U : Matrix (ZMod d) (ZMod d) ℂ) :
    siteOp C.inX U = siteOp (fun t => C.reg t = Reg.under) U *
      siteOp (fun t => C.reg t = Reg.hat) U := by
  rw [siteOp_eq_piOp, siteOp_eq_piOp, siteOp_eq_piOp, piOp_mul]
  congr 1
  funext t
  unfold EACSSCode.inX
  rcases reg_cases (C := C) t with hr | hr | hr | hr <;> simp [hr]

lemma L_eq (σ : ZMod d × β × E → ℂ)
    (Λ : (Fin m → ZMod d) → (C.ZIdx → ZMod d) → Matrix (Fin m → β) (Fin m → β) ℂ)
    (μ : C.Msg) (u : C.BarIdx → ZMod d) (b : Fin m → β) (e : Fin m → E)
    (τ : C.UnderIdx → ZMod d) (a' : Fin m → ZMod d) :
    loccL C σ Λ μ (u, b, e, τ, a') = ((d : ℂ) ^ C.ell)⁻¹ *
      ∑ z, siteOp (fun t => C.reg t = Reg.hat) (fourier d)ᴴ (lab C u μ.1 μ.2.1 τ) z *
        psi2 C σ Λ (z, b, e, a') := by
  obtain ⟨w, c, s, tt⟩ := μ
  unfold loccL psi2
  dsimp only
  simp only [alice_eq]
  have key : ∀ z, siteOp (fun t => C.reg t = Reg.hat) (fourier d)ᴴ (lab C u w c τ) z *
      ∑ b'', msqrt (Λ a' (C.synZ z)) b b'' * psi1 C σ (z, b'', e) =
      siteOp (fun t => C.reg t = Reg.hat) (fourier d)ᴴ (lab C u w c τ) z *
      ∑ b'', msqrt (Λ a' (C.bobSynZ (w, c, s, tt) τ)) b b'' * psi1 C σ (z, b'', e) := by
    intro z
    by_cases hz : siteOp (fun t => C.reg t = Reg.hat) (fourier d)ᴴ (lab C u w c τ) z = 0
    · rw [hz, zero_mul, zero_mul]
    · rw [synZ_eq u w c τ z (siteOp_ne _ _ _ _ hz) s tt]
  rw [Finset.sum_congr rfl (fun z _ => key z)]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun b'' _ => ?_
  ring

lemma LF_eq (σ : ZMod d × β × E → ℂ)
    (Λ : (Fin m → ZMod d) → (C.ZIdx → ZMod d) → Matrix (Fin m → β) (Fin m → β) ℂ)
    (μ : C.Msg) (u : C.BarIdx → ZMod d) (b : Fin m → β) (e : Fin m → E)
    (τ : C.UnderIdx → ZMod d) (a' : Fin m → ZMod d) :
    loccLF C σ Λ μ (u, b, e, τ, a') = ((d : ℂ) ^ C.ell)⁻¹ *
      psi3a C σ Λ (lab C u μ.1 μ.2.1 τ, b, e, a') := by
  obtain ⟨w, c, s, tt⟩ := μ
  unfold loccLF psi3a
  dsimp only
  simp only [L_eq]
  rw [siteOp_X]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [siteOp_sum (fun t => C.reg t = Reg.under) (fourier d)ᴴ (lab C u w c τ)
    (fun y => ∑ x, siteOp (fun t => C.reg t = Reg.hat) (fourier d)ᴴ y x * psi2 C σ Λ (x, b, e, a'))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [upd_under]
  have hp : ∏ t : {t // C.reg t = Reg.under}, (fourier d)ᴴ (lab C u w c τ t.1) (v t) =
      ∏ j : C.UnderIdx, star (fourier d (v j) (τ j)) := by
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [Matrix.conjTranspose_apply, lab_under]
  rw [hp]
  ring

lemma G_eq (σ : ZMod d × β × E → ℂ)
    (Λ : (Fin m → ZMod d) → (C.ZIdx → ZMod d) → Matrix (Fin m → β) (Fin m → β) ℂ)
    (Γ' : (Fin m → ZMod d) → (C.XIdx → ZMod d) →
      Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ)
    (μ : C.Msg) (u : C.BarIdx → ZMod d) (b : Fin m → β) (e : Fin m → E)
    (τ : C.UnderIdx → ZMod d) (a' : Fin m → ZMod d) (r : C.BarIdx → ZMod d) :
    loccG C σ Λ Γ' μ (u, b, e, τ, a', r) = ((d : ℂ) ^ C.ell)⁻¹ *
      psi3b C σ Λ Γ' (lab C u μ.1 μ.2.1 τ, b, e, a', r) := by
  obtain ⟨w, c, s, tt⟩ := μ
  unfold loccG psi3b
  dsimp only
  rw [synX_lab u w c τ s tt]
  simp only [LF_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a'' _ => Finset.sum_congr rfl fun b'' _ => ?_
  ring

noncomputable def Psic (σ : ZMod d × β × E → ℂ)
    (Λ : (Fin m → ZMod d) → (C.ZIdx → ZMod d) → Matrix (Fin m → β) (Fin m → β) ℂ)
    (Γ' : (Fin m → ZMod d) → (C.XIdx → ZMod d) →
      Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ)
    (x : Fin m → ZMod d) (b : Fin m → β) (e : Fin m → E) (a' : Fin m → ZMod d)
    (r : C.BarIdx → ZMod d) : ℂ :=
  ∑ y, siteOp (fun t => C.reg t = Reg.bar) (fourier d)ᴴ x y *
    (omegaPow (∑ i : C.BarIdx, r i * a' i.1) *
      ∑ z, siteOp (fun t => C.reg t = Reg.under) (fourier d) y z *
        psi3b C σ Λ Γ' (z, b, e, C.H⁻¹ *ᵥ a', r))

lemma branch_eq (σ : ZMod d × β × E → ℂ)
    (Λ : (Fin m → ZMod d) → (C.ZIdx → ZMod d) → Matrix (Fin m → β) (Fin m → β) ℂ)
    (Γ' : (Fin m → ZMod d) → (C.XIdx → ZMod d) →
      Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ)
    (μ : C.Msg) (u : C.BarIdx → ZMod d) (b : Fin m → β) (e : Fin m → E)
    (τ' : C.UnderIdx → ZMod d) (a' : Fin m → ZMod d) (r : C.BarIdx → ZMod d) :
    loccBranch C σ Λ Γ' μ (u, b, e, τ', a', r) = ((d : ℂ) ^ C.ell)⁻¹ *
      Psic C σ Λ Γ' (lab C u μ.1 μ.2.1 τ') b e a' r := by
  obtain ⟨w, c, s, tt⟩ := μ
  unfold loccBranch Psic
  dsimp only
  simp only [G_eq]
  rw [siteOp_sum (fun t => C.reg t = Reg.bar) (fourier d)ᴴ (lab C u w c τ')
    (fun y => omegaPow (∑ i : C.BarIdx, r i * a' i.1) *
      ∑ z, siteOp (fun t => C.reg t = Reg.under) (fourier d) y z *
        psi3b C σ Λ Γ' (z, b, e, C.H⁻¹ *ᵥ a', r))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [upd_bar]
  rw [siteOp_sum (fun t => C.reg t = Reg.under) (fourier d) (lab C v w c τ')
    (fun z => psi3b C σ Λ Γ' (z, b, e, C.H⁻¹ *ᵥ a', r))]
  have hp : ∏ t : {t // C.reg t = Reg.bar}, (fourier d)ᴴ (lab C u w c τ' t.1) (v t) =
      ∏ i : C.BarIdx, star (fourier d (v i) (u i)) := by
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [Matrix.conjTranspose_apply, lab_bar]
  rw [hp]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v' _ => ?_
  rw [upd_under]
  have hq : ∏ t : {t // C.reg t = Reg.under}, fourier d (lab C v w c τ' t.1) (v' t) =
      ∏ j : C.UnderIdx, fourier d (τ' j) (v' j) := by
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [lab_under]
  rw [hq]
  ring

lemma double_sum {ι : Type} [Fintype ι] (A B : Matrix ι ι ℂ) (V : ι → ℂ) (x : ι) :
    ∑ y, A x y * ∑ z, B y z * V z = ∑ z, (A * B) x z * V z := by
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  ring

lemma Psi_eq (σ : ZMod d × β × E → ℂ)
    (Λ : (Fin m → ZMod d) → (C.ZIdx → ZMod d) → Matrix (Fin m → β) (Fin m → β) ℂ)
    (Γ' : (Fin m → ZMod d) → (C.XIdx → ZMod d) →
      Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ)
    (x : Fin m → ZMod d) (b : Fin m → β) (e : Fin m → E) (a' : Fin m → ZMod d)
    (r : C.BarIdx → ZMod d) :
    Psi C σ Λ Γ' (x, b, e, a', r) =
      ∑ y, siteOp (fun t => C.reg t = Reg.hat) (fourier d) x y * Psic C σ Λ Γ' y b e a' r := by
  set V : (Fin m → ZMod d) → ℂ := fun z => psi3b C σ Λ Γ' (z, b, e, C.H⁻¹ *ᵥ a', r) with hV
  set ph := omegaPow (∑ i : C.BarIdx, r i * a' i.1) with hph
  have hL : Psi C σ Λ Γ' (x, b, e, a', r) = ∑ y, siteOp C.inBar (fourier d)ᴴ x y *
      (ph * ∑ z, siteOp C.inX (fourier d) y z * V z) := rfl
  have hR : ∀ y, Psic C σ Λ Γ' y b e a' r = ∑ y', siteOp (fun t => C.reg t = Reg.bar)
      (fourier d)ᴴ y y' * (ph * ∑ z, siteOp (fun t => C.reg t = Reg.under) (fourier d) y' z * V z) :=
    fun y => rfl
  rw [hL]
  simp only [hR]
  have h1 : ∀ y, ph * ∑ z, siteOp C.inX (fourier d) y z * V z =
      ∑ z, siteOp C.inX (fourier d) y z * (ph * V z) := by
    intro y; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
  have h2 : ∀ y, ph * ∑ z, siteOp (fun t => C.reg t = Reg.under) (fourier d) y z * V z =
      ∑ z, siteOp (fun t => C.reg t = Reg.under) (fourier d) y z * (ph * V z) := by
    intro y; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
  simp only [h1, h2]
  rw [double_sum, siteOp_ext C.inBar (fun t => C.reg t = Reg.bar) (fun t => Iff.rfl)]
  simp only [double_sum]
  have hM : siteOp (fun t => C.reg t = Reg.bar) (fourier d)ᴴ * siteOp C.inX (fourier d) =
      siteOp (fun t => C.reg t = Reg.hat) (fourier d) *
        (siteOp (fun t => C.reg t = Reg.bar) (fourier d)ᴴ *
          siteOp (fun t => C.reg t = Reg.under) (fourier d)) := by
    rw [siteOp_X]
    simp only [siteOp_eq_piOp, piOp_mul]
    congr 1
    funext t
    rcases reg_cases (C := C) t with hr | hr | hr | hr <;> simp [hr]
  rw [hM]

lemma orth_hat (v v' : C.HatIdx → ZMod d) :
    ∑ c : C.HatIdx → ZMod d, (∏ i, fourier d (c i) (v i)) * star (∏ i, fourier d (c i) (v' i)) =
      if v = v' then 1 else 0 := by
  simp only [star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => fourier d x (v i) * star (fourier d x (v' i)))]
  simp only [fourier_orth]
  by_cases h : v = v'
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ v' i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma hat_unit (P Q : (Fin m → ZMod d) → ℂ) (u u' : C.BarIdx → ZMod d)
    (w : C.CheckIdx → ZMod d) (τ : C.UnderIdx → ZMod d) :
    ∑ c : C.HatIdx → ZMod d,
      (∑ y, siteOp (fun t => C.reg t = Reg.hat) (fourier d) (lab C u w c τ) y * P y) *
        star (∑ y, siteOp (fun t => C.reg t = Reg.hat) (fourier d) (lab C u' w c τ) y * Q y) =
      ∑ c, P (lab C u w c τ) * star (Q (lab C u' w c τ)) := by
  have hs : ∀ (v0 : C.BarIdx → ZMod d) (c : C.HatIdx → ZMod d) (R : (Fin m → ZMod d) → ℂ),
      ∑ y, siteOp (fun t => C.reg t = Reg.hat) (fourier d) (lab C v0 w c τ) y * R y =
        ∑ v : C.HatIdx → ZMod d, (∏ i, fourier d (c i) (v i)) * R (lab C v0 w v τ) := by
    intro v0 c R
    rw [siteOp_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [upd_hat]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [lab_hat]
  simp only [hs]
  have hexp : ∀ c : C.HatIdx → ZMod d,
      (∑ v, (∏ i, fourier d (c i) (v i)) * P (lab C u w v τ)) *
        star (∑ v', (∏ i, fourier d (c i) (v' i)) * Q (lab C u' w v' τ)) =
      ∑ v, ∑ v', (P (lab C u w v τ) * star (Q (lab C u' w v' τ))) *
        ((∏ i, fourier d (c i) (v i)) * star (∏ i, fourier d (c i) (v' i))) := by
    intro c
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v' _ => ?_
    rw [star_mul']; ring
  simp only [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, orth_hat, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

lemma rhs_eq (σ : ZMod d × β × E → ℂ)
    (Λ : (Fin m → ZMod d) → (C.ZIdx → ZMod d) → Matrix (Fin m → β) (Fin m → β) ℂ)
    (Γ' : (Fin m → ZMod d) → (C.XIdx → ZMod d) →
      Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ)
    (u u' r r' : C.BarIdx → ZMod d) :
    margBarR C (Psi C σ Λ Γ') (u, r) (u', r') =
      ∑ b : Fin m → β, ∑ e : Fin m → E, ∑ a' : Fin m → ZMod d, ∑ w, ∑ c, ∑ τ,
        Psic C σ Λ Γ' (lab C u w c τ) b e a' r * star (Psic C σ Λ Γ' (lab C u' w c τ) b e a' r') := by
  unfold margBarR
  dsimp only
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [sum_rest C u u' (fun x => Psi C σ Λ Γ' (x, b, e, a', r))
    (fun x => star (Psi C σ Λ Γ' (x, b, e, a', r')))]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [Psi_eq]
  exact hat_unit C (fun y => Psic C σ Λ Γ' y b e a' r) (fun y => Psic C σ Λ Γ' y b e a' r') u u' w τ

lemma lhs_eq (σ : ZMod d × β × E → ℂ)
    (Λ : (Fin m → ZMod d) → (C.ZIdx → ZMod d) → Matrix (Fin m → β) (Fin m → β) ℂ)
    (Γ' : (Fin m → ZMod d) → (C.XIdx → ZMod d) →
      Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ)
    (u u' r r' : C.BarIdx → ZMod d) :
    loccBarR C σ Λ Γ' (u, r) (u', r') =
      ∑ b : Fin m → β, ∑ e : Fin m → E, ∑ a' : Fin m → ZMod d, ∑ w, ∑ c, ∑ τ,
        Psic C σ Λ Γ' (lab C u w c τ) b e a' r * star (Psic C σ Λ Γ' (lab C u' w c τ) b e a' r') := by
  unfold loccBarR
  dsimp only
  simp only [branch_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_congr rfl (fun μ _ => Finset.sum_comm), Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun c _ => ?_
  set K : ℂ := ((d : ℂ) ^ C.ell)⁻¹ with hKdef
  have hKs : star K = K := by simp [hKdef]
  have hK : ∀ z1 z2 : ℂ, (K * z1) * star (K * z2) = (K * K) * (z1 * star z2) := by
    intro z1 z2; rw [star_mul', hKs]; ring
  simp only [hK, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (C.UnderIdx → ZMod d) : ℂ) = (d : ℂ) ^ C.ell := by
    simp [Fintype.card_fun, ZMod.card, EACSSCode.ell]
  rw [hcard]
  have hd0 : ((d : ℂ) ^ C.ell) ≠ 0 := pow_ne_zero _ dC_ne
  rw [hKdef]
  field_simp

end Claims

end L4

/-- arXiv:2610.03674v1, Lemma 4, p. 9.
The quantum operation `W U_Γ U_Λ V` can be implemented by consuming `ℓ` entangled pairs and
transmitting `s_x + s_z + 2ℓ` dits of classical information: the explicit one-way LOCC protocol
of the proof (Alice measures `Ǎ` in the standard and `Â` in the Fourier basis and teleports `A̲`
with `ℓ` maximally entangled qudit pairs; Bob applies `U_Λ`, `U_Γ` and the controlled-`Z̄`
controlled on the received values and the teleported qudits) outputs the same state on `Ā R̄` as
`W U_Γ U_Λ V |σ⟩^{⊗m}|0⟩|0⟩`, and its message consists of `s_z + s_x + 2ℓ` dits. The net rate of
entanglement distillation is therefore `(1/m)(k − ℓ) log₂ d`. -/
theorem solution (d m : ℕ) [Fact d.Prime] {β E : Type} [Fintype β] [DecidableEq β] [Fintype E]
    [DecidableEq E] (C : EACSSCode d m) (hH : IsUnit C.H.det) (σ : ZMod d × β × E → ℂ)
    (hσ : IsUnitVec σ)
    (Λ : (Fin m → ZMod d) → (C.ZIdx → ZMod d) → Matrix (Fin m → β) (Fin m → β) ℂ)
    (hΛ : ∀ y, IsPOVM fun z => Λ z y)
    (Γ' : (Fin m → ZMod d) → (C.XIdx → ZMod d) →
      Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ)
    (hΓ : ∀ y, IsPOVM fun x => Γ' x y) :
    loccBarR C σ Λ Γ' = margBarR C (Psi C σ Λ Γ') ∧
      Fintype.card C.Msg = d ^ (C.sz + C.sx + 2 * C.ell) ∧
      netRate C = ((C.k : ℝ) - C.ell) * Real.logb 2 d / m := by
  refine ⟨?_, ?_, rfl⟩
  · ext ⟨u, r⟩ ⟨u', r'⟩
    rw [L4.lhs_eq, L4.rhs_eq]
  · simp [EACSSCode.Msg, Fintype.card_prod, Fintype.card_fun, ZMod.card, EACSSCode.sz,
      EACSSCode.sx, EACSSCode.ell]
    ring
