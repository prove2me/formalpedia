-- Prove2me | solution 1 for DepthOneCSS.steane_example
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:30:04.351103+00:00
-- url     : https://prove2.me/submissions/8fef315c-7e9c-4c71-b050-f79855f554b7

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling
import Definitions.hex_b4.hex_b5.Def_DepthOneCSS_Carbon

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Finset Matrix Complex

open DepthOneCSS

namespace P2M_369d4748

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma mem_perp (Y : Submodule (ZMod 2) (BVec ι)) (x : BVec ι) :
    x ∈ perp Y ↔ ∀ y ∈ Y, y ⬝ᵥ x = 0 := by
  simp [perp, LinearMap.BilinForm.mem_orthogonal_iff]

lemma add_self_bvec (g : BVec ι) : g + g = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  exact CharTwo.add_self_eq_zero (g i)

lemma pauliX_mulVec (g : BVec ι) (ψ : Vec ι) (x : BVec ι) :
    (pauliX g *ᵥ ψ) x = ψ (x + g) := by
  simp only [pauliX, mulVec, dotProduct, Matrix.of_apply]
  have hgg : g + g = 0 := add_self_bvec g
  have : ∀ y : BVec ι, (x = y + g) ↔ (y = x + g) := by
    intro y
    constructor
    · intro h; rw [h, add_assoc, hgg, add_zero]
    · intro h; rw [h, add_assoc, hgg, add_zero]
  simp_rw [this]
  simp

lemma pauliZ_mulVec (h : BVec ι) (ψ : Vec ι) (x : BVec ι) :
    (pauliZ h *ᵥ ψ) x = (-1 : ℂ) ^ (h ⬝ᵥ x).val * ψ x := by
  simp [pauliZ, mulVec_diagonal]

lemma mem_codeSpace (C : CSSCode ι) (ψ : Vec ι) :
    ψ ∈ codeSpace C ↔ (∀ g ∈ C.SX, pauliX g *ᵥ ψ = ψ) ∧ (∀ h ∈ C.SZ, pauliZ h *ᵥ ψ = ψ) := by
  simp [codeSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

lemma codeSpace_inv (C : CSSCode ι) {ψ : Vec ι} (hψ : ψ ∈ codeSpace C) {g : BVec ι}
    (hg : g ∈ C.SX) (x : BVec ι) : ψ (x + g) = ψ x := by
  rw [← pauliX_mulVec g ψ x, ((mem_codeSpace C ψ).1 hψ).1 g hg]

lemma codeSpace_supp (C : CSSCode ι) {ψ : Vec ι} (hψ : ψ ∈ codeSpace C) {x : BVec ι}
    (hx : x ∉ perp C.SZ) : ψ x = 0 := by
  rw [mem_perp] at hx
  push_neg at hx
  obtain ⟨h, hh, hne⟩ := hx
  have h1 : h ⬝ᵥ x = 1 := by
    have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    exact this _ hne
  have := congrFun (((mem_codeSpace C ψ).1 hψ).2 h hh) x
  rw [pauliZ_mulVec, h1] at this
  have h2 : ((1 : ZMod 2)).val = 1 := rfl
  rw [h2, pow_one] at this
  linear_combination -this / 2

lemma pauliX_mul (a b : BVec ι) : pauliX a * pauliX b = pauliX (a + b) := by
  ext x y
  simp only [pauliX, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (y + b)]
  · simp only [if_true]
    congr 1
    apply propext
    rw [add_assoc, add_comm b a]
  · intro z _ hz
    simp [hz]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma pauliX_zero : (pauliX (0 : BVec ι)) = 1 := by
  ext x y
  simp [pauliX, Matrix.one_apply]

/-- The scalar `1/√2`. -/
noncomputable abbrev rr : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

lemma sqrtX_mulVec (L : Finset ι) (g : Vec ι) (x : BVec ι) :
    (sqrtXParity L *ᵥ g) x = rr * (g x - I * g (x + ind L)) := by
  unfold sqrtXParity
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [pauliX_mulVec]

/-- The weight of a tuple of bits. -/
def tw {n : ℕ} (t : Fin n → ZMod 2) : ℕ := ∑ i, (t i).val

/-- Expansion of a product of `√X` parity rotations. -/
lemma prod_sqrtX_mulVec {n : ℕ} (L : Fin n → Finset ι) (φ : Vec ι) (x : BVec ι) :
    ((List.ofFn fun i => sqrtXParity (L i)).prod *ᵥ φ) x =
      rr ^ n * ∑ t : Fin n → ZMod 2, (-I) ^ (tw t) * φ (x + ∑ i, t i • ind (L i)) := by
  induction n generalizing x with
  | zero =>
    simp [tw]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ← Matrix.mulVec_mulVec, sqrtX_mulVec, ih, ih]
    have hsplit : ∀ F : (Fin (n+1) → ZMod 2) → ℂ, ∑ t, F t =
        ∑ t' : Fin n → ZMod 2, F (Fin.cons 0 t') + ∑ t' : Fin n → ZMod 2, F (Fin.cons 1 t') := by
      intro F
      rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => ZMod 2) (fun p => F (Fin.consEquiv _ p)) F
        (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide]
      rw [Finset.sum_pair (by decide)]
      rfl
    rw [hsplit]
    have htw : ∀ (b : ZMod 2) (t' : Fin n → ZMod 2),
        tw (Fin.cons b t' : Fin (n+1) → ZMod 2) = b.val + tw t' := by
      intro b t'
      simp [tw, Fin.sum_univ_succ]
    have hsum : ∀ (b : ZMod 2) (t' : Fin n → ZMod 2),
        ∑ i, (Fin.cons b t' : Fin (n+1) → ZMod 2) i • ind (L i) =
          b • ind (L 0) + ∑ i, t' i • ind (L i.succ) := by
      intro b t'
      simp [Fin.sum_univ_succ]
    simp only [htw, hsum]
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    simp only [ZMod.val_zero, zero_smul, zero_add, one_smul, hv1, pow_add, pow_one, add_assoc]
    have hB : ∀ (G : (Fin n → ZMod 2) → ℂ), ∑ t, -I * G t = -I * ∑ t, G t :=
      fun G => (Finset.mul_sum _ _ _).symm
    simp only [mul_assoc]
    rw [hB]
    ring

lemma val_add_mul (a b : ZMod 2) : (a + b).val + 2 * (a * b).val = a.val + b.val := by
  fin_cases a <;> fin_cases b <;> rfl

/-- Odd part of the expansion vanishes when the shift by the full set is a symmetry. -/
lemma odd_sum_zero {n : ℕ} (a : Fin n → BVec ι) (r : Fin n → ZMod 2) (hr : tw r = 4)
    (F : BVec ι → ℂ) (hF : ∀ y, F (y + ∑ i, r i • a i) = F y) (x : BVec ι) :
    ∑ t : Fin n → ZMod 2,
      (if t ⬝ᵥ r = 1 then (-I) ^ (tw t) * F (x + ∑ i, t i • a i) else 0) = 0 := by
  set G : (Fin n → ZMod 2) → ℂ := fun t =>
    if t ⬝ᵥ r = 1 then (-I) ^ (tw t) * F (x + ∑ i, t i • a i) else 0 with hG
  have hrr : r ⬝ᵥ r = 0 := by
    have h1 : r ⬝ᵥ r = ((tw r : ℕ) : ZMod 2) := by
      simp only [dotProduct, tw, Nat.cast_sum, ZMod.natCast_zmod_val]
      apply Finset.sum_congr rfl
      intro i _
      have : ∀ b : ZMod 2, b * b = b := by decide
      exact this _
    rw [h1, hr]
    rfl
  have key : ∀ t, G (t + r) = - G t := by
    intro t
    simp only [hG]
    have hdot : (t + r) ⬝ᵥ r = t ⬝ᵥ r := by rw [add_dotProduct, hrr, add_zero]
    rw [hdot]
    split_ifs with h
    · have hsum : ∑ i, (t + r) i • a i = ∑ i, t i • a i + ∑ i, r i • a i := by
        simp [add_smul, Finset.sum_add_distrib]
      rw [hsum, ← add_assoc, hF]
      set cnt := ∑ i, (t i * r i).val with hcnt
      have hw : tw (t + r) + 2 * cnt = tw t + 4 := by
        rw [← hr]
        simp only [tw, hcnt, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        exact val_add_mul _ _
      have hodd : Odd cnt := by
        rw [← ZMod.natCast_eq_one_iff_odd, hcnt, Nat.cast_sum]
        simp only [ZMod.natCast_zmod_val]
        exact h
      have hpow : (-I) ^ tw (t + r) = -(-I) ^ tw t := by
        have e1 : (-I) ^ tw (t + r) * (-I) ^ (2 * cnt) = (-I) ^ tw t * (-I) ^ 4 := by
          rw [← pow_add, ← pow_add, hw]
        have e2 : (-I) ^ (2 * cnt) = -1 := by
          rw [pow_mul]
          have : (-I) ^ 2 = -1 := by rw [neg_sq, I_sq]
          rw [this, hodd.neg_one_pow]
        have e3 : (-I : ℂ) ^ 4 = 1 := by
          rw [show 4 = 2 * 2 from rfl, pow_mul, neg_sq, I_sq]
          norm_num
        rw [e2, e3] at e1
        linear_combination -e1
      rw [hpow]
      ring
    · simp
  have h1 : ∑ t, G (t + r) = ∑ t, G t := Fintype.sum_equiv (Equiv.addRight r) _ _ (fun t => rfl)
  have h2 : ∑ t, G (t + r) = -∑ t, G t := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun t _ => key t)
  have h3 : ∑ t, G t = -∑ t, G t := h1.symm.trans h2
  linear_combination h3 / 2

lemma permOp_mulVec (f : BVec ι → BVec ι) (hf : ∀ x, f (f x) = x) (ψ : Vec ι) (x : BVec ι) :
    (permOp f *ᵥ ψ) x = ψ (f x) := by
  simp only [permOp, mulVec, dotProduct, Matrix.of_apply]
  have : ∀ y : BVec ι, (x = f y) ↔ (y = f x) := by
    intro y
    constructor
    · intro h; rw [h, hf]
    · intro h; rw [h, hf]
  simp_rw [this]
  simp

lemma conj_diag (e : BVec ι ≃ BVec ι) (d : BVec ι → ℂ) :
    permOp (⇑e) * Matrix.diagonal d * (permOp (⇑e))ᴴ = Matrix.diagonal (d ∘ e.symm) := by
  ext x y
  simp only [Matrix.mul_apply, permOp, Matrix.diagonal, Matrix.conjTranspose_apply,
    Matrix.of_apply, mul_ite, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Function.comp_apply]
  rw [← e.symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp [hxy, Ne.symm hxy]

lemma dot_ind (h : BVec ι) (S : Finset ι) : h ⬝ᵥ ind S = ∑ j ∈ S, h j := by
  simp [ind, dotProduct, mul_ite, Finset.sum_ite_mem]

lemma val_add_eq (a b : ZMod 2) : (a + b).val = (a.val + b.val) % 2 := by
  fin_cases a <;> fin_cases b <;> rfl

lemma neg_one_pow_val_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rw [val_add_eq, ← neg_one_pow_eq_pow_mod_two, pow_add]

end General

section Coupling

variable {τ : Type*} [Fintype τ] [DecidableEq τ]

lemma joinVec_parts (x : BVec (τ ⊕ τ)) : joinVec (seedPart x) (kernelPart x) = x := by
  funext j
  cases j <;> rfl

lemma uMap_one_apply (x : BVec (τ ⊕ τ)) :
    uMap (1 : Matrix τ τ (ZMod 2)) x = joinVec (seedPart x + kernelPart x) (kernelPart x) := by
  simp [uMap]

lemma uMap_invol (x : BVec (τ ⊕ τ)) : uMap (1 : Matrix τ τ (ZMod 2)) (uMap 1 x) = x := by
  rw [uMap_one_apply, uMap_one_apply]
  show joinVec (seedPart x + kernelPart x + kernelPart x) (kernelPart x) = x
  rw [add_assoc, add_self_bvec, add_zero, joinVec_parts]

lemma vMap_zero (x : BVec (τ ⊕ τ)) : vMap (0 : Matrix τ τ (ZMod 2)) x = x := by
  rw [vMap, Matrix.zero_mulVec, add_zero, joinVec_parts]

lemma opW_mulVec (φ : Vec (τ ⊕ τ)) (x : BVec (τ ⊕ τ)) :
    (opW (1 : Matrix τ τ (ZMod 2)) 0 *ᵥ φ) x = φ (uMap 1 x) := by
  unfold opW opU opV
  rw [← Matrix.mulVec_mulVec, permOp_mulVec _ uMap_invol,
    permOp_mulVec _ (fun x => by rw [vMap_zero, vMap_zero]), vMap_zero]

lemma opW_eq : opW (1 : Matrix τ τ (ZMod 2)) 0 = permOp (uMap 1) := by
  unfold opW opU opV
  have : permOp (vMap (0 : Matrix τ τ (ZMod 2))) = 1 := by
    ext x y
    simp [permOp, vMap_zero, Matrix.one_apply]
  rw [this, mul_one]

/-- `U_1` as a linear map. -/
def uLin : BVec (τ ⊕ τ) →ₗ[ZMod 2] BVec (τ ⊕ τ) where
  toFun := uMap (1 : Matrix τ τ (ZMod 2))
  map_add' := by
    intro x y
    simp only [uMap_one_apply]
    funext j
    cases j <;> simp [joinVec, seedPart, kernelPart] <;> abel
  map_smul' := by
    intro c x
    simp only [uMap_one_apply]
    funext j
    cases j <;> simp [joinVec, seedPart, kernelPart, mul_add]

lemma uLin_apply (x : BVec (τ ⊕ τ)) : (uLin : BVec (τ ⊕ τ) →ₗ[ZMod 2] _) x = uMap 1 x := rfl

/-- The supports of the rotations. -/
def Lc (c : BVec τ) (i : τ) : Finset (τ ⊕ τ) := if c i = 1 then {Sum.inr i} else {Sum.inl i}

/-- The supports of the conjugated rotations. -/
def Lc' (c : BVec τ) (i : τ) : Finset (τ ⊕ τ) :=
  if c i = 1 then {Sum.inl i, Sum.inr i} else {Sum.inl i}

lemma uMap_ind (c : BVec τ) (i : τ) :
    uMap (1 : Matrix τ τ (ZMod 2)) (ind (Lc c i)) = ind (Lc' c i) := by
  rw [uMap_one_apply]
  funext j
  unfold Lc Lc'
  split_ifs with h
  · cases j with
    | inl k =>
      by_cases hk : k = i
      · subst hk; simp [joinVec, seedPart, kernelPart, ind]
      · simp [joinVec, seedPart, kernelPart, ind, hk]
    | inr k =>
      by_cases hk : k = i
      · subst hk; simp [joinVec, seedPart, kernelPart, ind]
      · simp [joinVec, seedPart, kernelPart, ind, hk]
  · cases j with
    | inl k =>
      by_cases hk : k = i
      · subst hk; simp [joinVec, seedPart, kernelPart, ind]
      · simp [joinVec, seedPart, kernelPart, ind, hk]
    | inr k => simp [joinVec, seedPart, kernelPart, ind]

lemma conj_layer {n : ℕ} (L L' : Fin n → Finset (τ ⊕ τ))
    (hL : ∀ i, uMap (1 : Matrix τ τ (ZMod 2)) (ind (L i)) = ind (L' i)) (φ : Vec (τ ⊕ τ)) :
    (List.ofFn fun i => sqrtXParity (L i)).prod *ᵥ (opW (1 : Matrix τ τ (ZMod 2)) 0 *ᵥ φ) =
      opW (1 : Matrix τ τ (ZMod 2)) 0 *ᵥ ((List.ofFn fun i => sqrtXParity (L' i)).prod *ᵥ φ) := by
  funext x
  rw [prod_sqrtX_mulVec, opW_mulVec, prod_sqrtX_mulVec]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [opW_mulVec]
  congr 2
  rw [← uLin_apply, map_add, map_sum, uLin_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, uLin_apply, hL]

lemma sum_smul_indL' (c t : BVec τ) :
    ∑ i, t i • ind (Lc' c i) = joinVec t (fun i => if c i = 1 then t i else 0) := by
  funext j
  rw [Finset.sum_apply]
  cases j with
  | inl k =>
    rw [Finset.sum_eq_single k]
    · simp [Lc', ind, joinVec]
      split_ifs <;> simp
    · intro i _ hik
      simp [Lc', ind]
      split_ifs <;> simp [Ne.symm hik]
    · intro h; exact absurd (Finset.mem_univ k) h
  | inr k =>
    rw [Finset.sum_eq_single k]
    · by_cases h : c k = 1 <;> simp [Lc', ind, joinVec, h]
    · intro i _ hik
      simp [Lc', ind]
      split_ifs <;> simp [Ne.symm hik]
    · intro h; exact absurd (Finset.mem_univ k) h

lemma sum_smul_ind_single (t : BVec τ) : ∑ i, t i • ind ({i} : Finset τ) = t := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [ind]
  · intro i _ hij
    simp [ind, Ne.symm hij]
  · intro h; exact absurd (Finset.mem_univ j) h

lemma joinVec_dot (a b : BVec τ) (u v : BVec τ) :
    joinVec a u ⬝ᵥ joinVec b v = a ⬝ᵥ b + u ⬝ᵥ v := by
  simp [joinVec, dotProduct, Fintype.sum_sum_type]

lemma mem_prodSub' (A B : Submodule (ZMod 2) (BVec τ)) (x : BVec (τ ⊕ τ)) :
    x ∈ prodSub A B ↔ seedPart x ∈ A ∧ kernelPart x ∈ B := by
  simp [prodSub, Submodule.mem_inf, Submodule.mem_comap]
  rfl

lemma dot_Lc (c : BVec τ) (i : τ) :
    (inrVec c : BVec (τ ⊕ τ)) ⬝ᵥ ind (Lc c i) = c i := by
  rw [dot_ind]
  unfold Lc
  split_ifs with h
  · simp [inrVec, joinVec, h]
  · simp only [Finset.sum_singleton, inrVec, joinVec, Sum.elim_inl, Pi.zero_apply]
    have : ∀ b : ZMod 2, b ≠ 1 → b = 0 := by decide
    exact (this _ h).symm

lemma part2 (c : BVec τ) :
    (univ.filter fun i => (inrVec c : BVec (τ ⊕ τ)) ⬝ᵥ ind (Lc c i) = 1).card = wt c := by
  simp_rw [dot_Lc]
  unfold wt supp
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have : ∀ b : ZMod 2, b = 1 ↔ b ≠ 0 := by decide
  exact this _

lemma sum_ind_Lc (c : BVec τ) :
    ∑ i ∈ univ.filter (fun i => c i = 1), ind (Lc c i) = (inrVec c : BVec (τ ⊕ τ)) := by
  funext j
  rw [Finset.sum_apply]
  cases j with
  | inl k =>
    apply Finset.sum_eq_zero
    intro i hi
    have hci : c i = 1 := (Finset.mem_filter.1 hi).2
    simp [Lc, hci, ind, inrVec, joinVec]
  | inr k =>
    rw [Finset.sum_eq_single k]
    · by_cases hck : c k = 1
      · simp [Lc, hck, ind, inrVec, joinVec]
      · have : c k = 0 := by
          have := fun b : ZMod 2 => (show b ≠ 1 → b = 0 by revert b; decide)
          exact this _ hck
        simp [Lc, hck, ind, inrVec, joinVec, this]
    · intro i hi hik
      have hci : c i = 1 := (Finset.mem_filter.1 hi).2
      simp [Lc, hci, ind, Ne.symm hik]
    · intro hk
      have hck : ¬ c k = 1 := fun h => hk (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      simp [Lc, ind, hck]

/-- The kernel of the example. -/
def Kc (c : BVec τ) : CSSCode τ :=
  ⟨perp (Submodule.span (ZMod 2) {c}), Submodule.span (ZMod 2) {c}⟩

lemma mem_perp_span (c g : BVec τ) :
    g ∈ perp (Submodule.span (ZMod 2) {c}) ↔ c ⬝ᵥ g = 0 := by
  rw [mem_perp]
  constructor
  · intro h
    exact h c (Submodule.mem_span_singleton_self c)
  · intro h y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [smul_dotProduct, h, smul_zero]

lemma part4 (C : CSSCode τ) (c : BVec τ) (hc : c ∈ C.SX) (hcc : c ⬝ᵥ c = 0) :
    (inrVec c : BVec (τ ⊕ τ)) ∈ (coupledCode C (Kc c) 1 0).SX := by
  show _ ∈ (prodSub C.SX (Kc c).SX).map (matE (1 : Matrix τ τ (ZMod 2)) 0).mulVecLin
  refine Submodule.mem_map.2 ⟨joinVec c c, ?_, ?_⟩
  · rw [mem_prodSub']
    refine ⟨hc, ?_⟩
    show c ∈ perp (Submodule.span (ZMod 2) {c})
    rw [mem_perp_span]
    exact hcc
  · simp only [Matrix.mulVecLin_apply, matE]
    rw [show (joinVec c c : BVec (τ ⊕ τ)) = Sum.elim c c from rfl, Matrix.fromBlocks_mulVec]
    funext j
    cases j with
    | inl k =>
      simp [inrVec, joinVec]
      exact CharTwo.add_self_eq_zero (c k)
    | inr k => simp [inrVec, joinVec]

lemma part1 (c : BVec τ) :
    opW (1 : Matrix τ τ (ZMod 2)) 0 * pauliZ (inrVec c : BVec (τ ⊕ τ)) *
        (opW (1 : Matrix τ τ (ZMod 2)) 0)ᴴ =
      pauliZ (inrVec c : BVec (τ ⊕ τ)) := by
  rw [opW_eq]
  have hinv : Function.Involutive (uMap (1 : Matrix τ τ (ZMod 2))) := uMap_invol
  have e := conj_diag (hinv.toPerm _)
    (fun x => (-1 : ℂ) ^ ((inrVec c : BVec (τ ⊕ τ)) ⬝ᵥ x).val)
  rw [Function.Involutive.coe_toPerm, Function.Involutive.toPerm_symm,
    Function.Involutive.coe_toPerm] at e
  unfold pauliZ
  rw [e]
  have hdot : ∀ y : BVec (τ ⊕ τ),
      (inrVec c : BVec (τ ⊕ τ)) ⬝ᵥ y = c ⬝ᵥ kernelPart y := by
    intro y
    conv_lhs => rw [← joinVec_parts y]
    rw [inrVec, joinVec_dot, zero_dotProduct, zero_add]
  have hf : ((fun x => (-1 : ℂ) ^ ((inrVec c : BVec (τ ⊕ τ)) ⬝ᵥ x).val) ∘
      uMap (1 : Matrix τ τ (ZMod 2))) = fun x => (-1 : ℂ) ^ ((inrVec c : BVec (τ ⊕ τ)) ⬝ᵥ x).val := by
    funext x
    simp only [Function.comp_apply]
    rw [hdot, hdot, uMap_one_apply]
    rfl
  rw [hf]

end Coupling

section Steane

/-- The eight codewords of the Steane stabilizer space. -/
def stSet : Finset (BVec (Fin 7)) :=
  {![0,0,0,0,0,0,0], ![1,0,1,0,1,0,1], ![0,1,1,0,0,1,1], ![0,0,0,1,1,1,1],
   ![1,1,0,0,1,1,0], ![1,0,1,1,0,1,0], ![0,1,1,1,1,0,0], ![1,1,0,1,0,0,1]}

lemma stSet_add : ∀ a ∈ stSet, ∀ b ∈ stSet, a + b ∈ stSet := by decide +kernel

lemma stSet_zero : (0 : BVec (Fin 7)) ∈ stSet := by decide +kernel

lemma stSet_smul : ∀ c : ZMod 2, ∀ a ∈ stSet, c • a ∈ stSet := by decide +kernel

lemma stSet_dot : ∀ a ∈ stSet, ∀ b ∈ stSet, a ⬝ᵥ b = 0 := by decide +kernel

lemma stSet_wt : ∀ a ∈ stSet, a = 0 ∨ ∑ i, (a i).val = 4 := by decide +kernel

/-- The submodule with carrier `stSet`. -/
def stSub : Submodule (ZMod 2) (BVec (Fin 7)) where
  carrier := {v | v ∈ stSet}
  add_mem' := fun ha hb => stSet_add _ ha _ hb
  zero_mem' := stSet_zero
  smul_mem' := fun c _ ha => stSet_smul c _ ha

lemma steane_le : steane.SX ≤ stSub := by
  unfold steane CSSCode.ofChecks
  simp only
  rw [Submodule.span_le]
  intro v hv
  simp only [Set.mem_setOf_eq, List.mem_map, List.mem_finRange, true_and] at hv
  obtain ⟨j, rfl⟩ := hv
  show _ ∈ stSet
  revert j
  decide +kernel

lemma steane_SZ : steane.SZ = steane.SX := rfl

lemma steane_dot {v w : BVec (Fin 7)} (hv : v ∈ steane.SX) (hw : w ∈ steane.SX) : v ⬝ᵥ w = 0 :=
  stSet_dot v (steane_le hv) w (steane_le hw)

lemma steane_wt {v : BVec (Fin 7)} (hv : v ∈ steane.SX) : v = 0 ∨ tw v = 4 :=
  stSet_wt v (steane_le hv)

lemma tw_eq_wt {n : ℕ} (v : Fin n → ZMod 2) : tw v = wt v := by
  unfold tw wt supp
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  have : ∀ b : ZMod 2, b.val = if b ≠ 0 then 1 else 0 := by decide
  exact this _


lemma list_prod_smul_pauliX {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} (l : List α)
    (a : α → BVec ι) :
    (l.map fun i => I • pauliX (a i)).prod = I ^ l.length • pauliX (l.map a).sum := by
  induction l with
  | nil => simp [pauliX_zero]
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.length_cons, List.map_cons, List.sum_cons,
      smul_mul_smul, pauliX_mul, pow_succ']

lemma finRange_filter_sum {n : ℕ} (p : Fin n → Prop) [DecidablePred p] {M : Type*}
    [AddCommMonoid M] (f : Fin n → M) :
    (((List.finRange n).filter (fun i => p i)).map f).sum = ∑ i ∈ univ.filter p, f i := by
  rw [Finset.sum, Finset.filter_val, Fin.univ_def]
  simp [Multiset.filter_coe]

lemma finRange_filter_length {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    ((List.finRange n).filter (fun i => p i)).length = (univ.filter p).card := by
  rw [Finset.card, Finset.filter_val, Fin.univ_def]
  simp [Multiset.filter_coe]

lemma part3 {n : ℕ} (c : BVec (Fin n)) :
    (((List.finRange n).filter fun i => (inrVec c : BVec (Fin n ⊕ Fin n)) ⬝ᵥ ind (Lc c i) = 1).map
        fun i => I • pauliX (ind (Lc c i))).prod =
      I ^ (wt c) • pauliX (inrVec c : BVec (Fin n ⊕ Fin n)) := by
  rw [list_prod_smul_pauliX, finRange_filter_length, finRange_filter_sum, part2]
  congr 2
  simp_rw [dot_Lc]
  exact sum_ind_Lc c

lemma sq_sign (a : ZMod 2) : (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ a.val = 1 := by
  rw [← pow_add]
  exact Even.neg_one_pow ⟨_, rfl⟩

lemma part5_gen {n : ℕ} (C : CSSCode (Fin n)) (hCZ : C.SZ = C.SX)
    (hwt : ∀ v ∈ C.SX, v = 0 ∨ tw v = 4) (hdot : ∀ v ∈ C.SX, ∀ w ∈ C.SX, v ⬝ᵥ w = 0)
    (c : BVec (Fin n)) (hc : c ∈ C.SX) (φ : Vec (Fin n ⊕ Fin n))
    (hφ : φ ∈ codeSpace (C.prod (Kc c))) :
    (List.ofFn fun i => sqrtXParity (Lc' c i)).prod *ᵥ φ ∈ codeSpace (C.prod (Kc c)) := by
  rw [mem_codeSpace]
  refine ⟨fun g hg => ?_, fun h hh => ?_⟩
  · funext x
    rw [pauliX_mulVec, prod_sqrtX_mulVec, prod_sqrtX_mulVec]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [add_right_comm, codeSpace_inv _ hφ hg]
  · funext x
    rw [pauliZ_mulVec, prod_sqrtX_mulVec]
    set r : BVec (Fin n) := fun i => h ⬝ᵥ ind (Lc' c i) with hr
    obtain ⟨hh1, hh2⟩ := (mem_prodSub' _ _ h).1 hh
    obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.1 hh2
    have hr_eq : r = seedPart h + kernelPart h := by
      funext i
      simp only [hr, dot_ind, Lc']
      split_ifs with hci
      · rw [Finset.sum_pair (by simp)]
        rfl
      · rw [Finset.sum_singleton]
        have hci0 : c i = 0 := by
          have := fun b : ZMod 2 => (show b ≠ 1 → b = 0 by revert b; decide)
          exact this _ hci
        have : kernelPart h i = 0 := by
          rw [← hμ]
          simp only [Pi.smul_apply, smul_eq_mul, hci0, mul_zero]
        simp only [Pi.add_apply, this, add_zero]
        rfl
    have hrS : r ∈ C.SX := by
      rw [hr_eq]
      apply Submodule.add_mem
      · rw [← hCZ]
        exact hh1
      · rw [← hμ]
        exact Submodule.smul_mem _ _ hc
    have hZφ : ∀ y, (-1 : ℂ) ^ (h ⬝ᵥ y).val * φ y = φ y := fun y => by
      have := congrFun (((mem_codeSpace _ φ).1 hφ).2 h hh) y
      rw [pauliZ_mulVec] at this
      exact this
    have hdotv : ∀ t : Fin n → ZMod 2, h ⬝ᵥ (∑ i, t i • ind (Lc' c i)) = t ⬝ᵥ r := by
      intro t
      rw [dotProduct_sum]
      simp only [dotProduct_smul, smul_eq_mul]
      rfl
    have hterm : ∀ t : Fin n → ZMod 2,
        (-1 : ℂ) ^ (h ⬝ᵥ x).val * φ (x + ∑ i, t i • ind (Lc' c i)) =
          (-1 : ℂ) ^ (t ⬝ᵥ r).val * φ (x + ∑ i, t i • ind (Lc' c i)) := by
      intro t
      conv_lhs => rw [← hZφ (x + _)]
      rw [dotProduct_add, hdotv, neg_one_pow_val_add, ← mul_assoc, ← mul_assoc, sq_sign, one_mul]
    have hodd : ∑ t : Fin n → ZMod 2, (if t ⬝ᵥ r = 1 then
        (-I) ^ (tw t) * φ (x + ∑ i, t i • ind (Lc' c i)) else 0) = 0 := by
      rcases hwt r hrS with h0 | h4
      · apply Finset.sum_eq_zero
        intro t _
        rw [h0, dotProduct_zero]
        simp
      · apply odd_sum_zero _ r h4
        intro y
        apply codeSpace_inv _ hφ
        rw [sum_smul_indL']
        show joinVec r _ ∈ prodSub C.SX (perp (Submodule.span (ZMod 2) {c}))
        rw [mem_prodSub']
        refine ⟨hrS, ?_⟩
        show (fun i => if c i = 1 then r i else 0) ∈ perp (Submodule.span (ZMod 2) {c})
        rw [mem_perp_span]
        have e1 : c ⬝ᵥ (fun i => if c i = 1 then r i else 0) = c ⬝ᵥ r := by
          simp only [dotProduct]
          apply Finset.sum_congr rfl
          intro i _
          split_ifs with hci
          · rfl
          · have hci0 : c i = 0 := by
              have := fun b : ZMod 2 => (show b ≠ 1 → b = 0 by revert b; decide)
              exact this _ hci
            rw [hci0, zero_mul, zero_mul]
        rw [e1, hdot c hc r hrS]
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    have hsplit : ∀ t : Fin n → ZMod 2,
        (-I) ^ (tw t) * ((-1 : ℂ) ^ (t ⬝ᵥ r).val * φ (x + ∑ i, t i • ind (Lc' c i))) =
          (-I) ^ (tw t) * φ (x + ∑ i, t i • ind (Lc' c i)) -
            2 * (if t ⬝ᵥ r = 1 then (-I) ^ (tw t) * φ (x + ∑ i, t i • ind (Lc' c i)) else 0) := by
      intro t
      rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (t ⬝ᵥ r) with h0 | h1
      · rw [h0]
        simp
      · rw [h1, hv1]
        simp only [if_true, pow_one]
        ring
    calc (-1 : ℂ) ^ (h ⬝ᵥ x).val * (rr ^ n * ∑ t : Fin n → ZMod 2,
            (-I) ^ (tw t) * φ (x + ∑ i, t i • ind (Lc' c i)))
        = rr ^ n * ∑ t : Fin n → ZMod 2,
            (-I) ^ (tw t) * ((-1 : ℂ) ^ (h ⬝ᵥ x).val * φ (x + ∑ i, t i • ind (Lc' c i))) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t _
          ring
      _ = rr ^ n * ∑ t : Fin n → ZMod 2,
            (-I) ^ (tw t) * ((-1 : ℂ) ^ (t ⬝ᵥ r).val * φ (x + ∑ i, t i • ind (Lc' c i))) := by
          congr 1
          apply Finset.sum_congr rfl
          intro t _
          rw [hterm]
      _ = rr ^ n * ∑ t : Fin n → ZMod 2, (-I) ^ (tw t) * φ (x + ∑ i, t i • ind (Lc' c i)) := by
          congr 1
          simp_rw [hsplit]
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hodd, mul_zero, sub_zero]

lemma tensorVec_add_joinVec {n : ℕ} (ψ χ : Vec (Fin n)) (x : BVec (Fin n ⊕ Fin n))
    (a b : BVec (Fin n)) :
    tensorVec ψ χ (x + joinVec a b) = ψ (seedPart x + a) * χ (kernelPart x + b) := rfl

lemma part6_gen {n : ℕ} (C : CSSCode (Fin n)) (c : BVec (Fin n)) (hc : c ∈ C.SX)
    (htw : tw c = 4) (ψ : Vec (Fin n)) (hψ : ψ ∈ codeSpace C) (χ : Vec (Fin n))
    (hχ : χ ∈ codeSpace (Kc c)) :
    (List.ofFn fun i => sqrtXParity (Lc c i)).prod *ᵥ
        (opW (1 : Matrix (Fin n) (Fin n) (ZMod 2)) 0 *ᵥ tensorVec ψ χ) =
      opW (1 : Matrix (Fin n) (Fin n) (ZMod 2)) 0 *ᵥ
        tensorVec ((List.ofFn fun i : Fin n => sqrtXParity {i}).prod *ᵥ ψ) χ := by
  rw [conj_layer (Lc c) (Lc' c) (uMap_ind c)]
  congr 1
  funext x
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0] at htw
    simp [tw] at htw
  obtain ⟨j0, hj0⟩ : ∃ j0, c j0 = 1 := by
    by_contra hne
    push_neg at hne
    apply hc0
    funext j
    have := fun b : ZMod 2 => (show b ≠ 1 → b = 0 by revert b; decide)
    exact this _ (hne j)
  set e : BVec (Fin n) := Pi.single j0 1 with he
  have hχK : ∀ g, c ⬝ᵥ g = 0 → ∀ y, χ (y + g) = χ y := fun g hg y =>
    codeSpace_inv (Kc c) hχ ((mem_perp_span c g).2 hg) y
  have hrc : ∀ t : Fin n → ZMod 2, c ⬝ᵥ (fun i => if c i = 1 then t i else 0) = t ⬝ᵥ c := by
    intro t
    simp only [dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with hci
    · rw [hci, one_mul, mul_one]
    · have hci0 : c i = 0 := by
        have := fun b : ZMod 2 => (show b ≠ 1 → b = 0 by revert b; decide)
        exact this _ hci
      rw [hci0, zero_mul, mul_zero]
  have hce : c ⬝ᵥ e = 1 := by rw [he, dotProduct_single, hj0, mul_one]
  have hχt : ∀ (u : BVec (Fin n)) (t : Fin n → ZMod 2),
      χ (u + fun i => if c i = 1 then t i else 0) = if t ⬝ᵥ c = 1 then χ (u + e) else χ u := by
    intro u t
    split_ifs with h1
    · have := hχK ((fun i => if c i = 1 then t i else 0) + e)
        (by rw [dotProduct_add, hrc, h1, hce]; rfl) (u + e)
      rw [← this]
      congr 1
      have h2 : u + e + ((fun i => if c i = 1 then t i else 0) + e) =
          (u + fun i => if c i = 1 then t i else 0) + (e + e) := by abel
      rw [h2, add_self_bvec, add_zero]
    · have h0 : t ⬝ᵥ c = 0 := by
        have := fun b : ZMod 2 => (show b ≠ 1 → b = 0 by revert b; decide)
        exact this _ h1
      exact hχK _ (by rw [hrc, h0]) u
  have hodd := odd_sum_zero (fun i => ind ({i} : Finset (Fin n))) c htw ψ
    (fun y => by rw [sum_smul_ind_single]; exact codeSpace_inv C hψ hc y) (seedPart x)
  simp only [sum_smul_ind_single] at hodd
  rw [prod_sqrtX_mulVec]
  simp only [sum_smul_indL', tensorVec_add_joinVec, hχt]
  show _ = ((List.ofFn fun i : Fin n => sqrtXParity {i}).prod *ᵥ ψ) (seedPart x) *
    χ (kernelPart x)
  rw [prod_sqrtX_mulVec]
  simp only [sum_smul_ind_single]
  have hterm : ∀ t : Fin n → ZMod 2,
      (-I) ^ (tw t) * (ψ (seedPart x + t) *
        (if t ⬝ᵥ c = 1 then χ (kernelPart x + e) else χ (kernelPart x))) =
      (-I) ^ (tw t) * ψ (seedPart x + t) * χ (kernelPart x) +
        (if t ⬝ᵥ c = 1 then (-I) ^ (tw t) * ψ (seedPart x + t) else 0) *
          (χ (kernelPart x + e) - χ (kernelPart x)) := by
    intro t
    split_ifs <;> ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hodd, zero_mul, add_zero]
  ring

end Steane

end P2M_369d4748

open P2M_369d4748 in
theorem solution (c : BVec (Fin 7)) (hc : c ∈ steane.SX) (hw : wt c = 4) :
    let K : CSSCode (Fin 7) :=
      ⟨perp (Submodule.span (ZMod 2) {c}), Submodule.span (ZMod 2) {c}⟩
    let L : Fin 7 → Finset (Fin 7 ⊕ Fin 7) :=
      fun i => if c i = 1 then {Sum.inr i} else {Sum.inl i}
    opW (1 : Matrix (Fin 7) (Fin 7) (ZMod 2)) 0 * pauliZ (inrVec c : BVec (Fin 7 ⊕ Fin 7)) *
        (opW (1 : Matrix (Fin 7) (Fin 7) (ZMod 2)) 0)ᴴ = pauliZ (inrVec c : BVec (Fin 7 ⊕ Fin 7)) ∧
    (univ.filter fun i => (inrVec c : BVec (Fin 7 ⊕ Fin 7)) ⬝ᵥ ind (L i) = 1).card = 4 ∧
    (((List.finRange 7).filter fun i => (inrVec c : BVec (Fin 7 ⊕ Fin 7)) ⬝ᵥ ind (L i) = 1).map
        fun i => I • pauliX (ind (L i))).prod = pauliX (inrVec c : BVec (Fin 7 ⊕ Fin 7)) ∧
    (inrVec c : BVec (Fin 7 ⊕ Fin 7)) ∈ (coupledCode steane K 1 0).SX ∧
    (∀ ψ ∈ coupledSpace steane K 1 0,
      (List.ofFn fun i => sqrtXParity (L i)).prod *ᵥ ψ ∈ coupledSpace steane K 1 0) ∧
    ∀ ψ ∈ codeSpace steane, ∀ χ ∈ codeSpace K,
      (List.ofFn fun i => sqrtXParity (L i)).prod *ᵥ (opW 1 0 *ᵥ tensorVec ψ χ) =
        opW 1 0 *ᵥ tensorVec ((List.ofFn fun i : Fin 7 => sqrtXParity {i}).prod *ᵥ ψ) χ := by
  intro K L
  have htw : tw c = 4 := by rw [tw_eq_wt]; exact hw
  have hcc : c ⬝ᵥ c = 0 := steane_dot hc hc
  have hKc : K = Kc c := rfl
  have hLc : L = Lc c := rfl
  rw [hKc, hLc]
  refine ⟨part1 c, ?_, ?_, part4 steane c hc hcc, ?_, ?_⟩
  · rw [part2, hw]
  · rw [part3, hw]
    have : (I : ℂ) ^ 4 = 1 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, I_sq]
      norm_num
    rw [this, one_smul]
  · intro ψ hψ
    unfold coupledSpace at hψ ⊢
    obtain ⟨φ, hφ, rfl⟩ := Submodule.mem_map.1 hψ
    simp only [Matrix.mulVecLin_apply]
    rw [conj_layer (Lc c) (Lc' c) (uMap_ind c)]
    exact Submodule.mem_map.2 ⟨_, part5_gen steane steane_SZ (fun v hv => steane_wt hv)
      (fun v hv w hw' => steane_dot hv hw') c hc φ hφ, rfl⟩
  · intro ψ hψ χ hχ
    exact part6_gen steane c hc htw ψ hψ χ hχ
