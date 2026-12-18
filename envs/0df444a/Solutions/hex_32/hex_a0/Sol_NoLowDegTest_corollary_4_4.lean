-- Prove2me | solution 1 for NoLowDegTest.corollary_4_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:30:12.911207+00:00
-- url     : https://prove2.me/submissions/6444f386-8dd0-4a56-993b-3796cd8c51bb

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_98.hex_b0.Def_NoLowDegTest_Learning
import Theorems.hex_a4.hex_88.Thm_NoLowDegTest_fact_2_7
import Theorems.hex_8d.hex_9c.Thm_NoLowDegTest_lemma_2_9

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Matrix ComplexOrder

open NoLowDegTest

namespace L42

/-- The spectral form `U diag(f(λ)) U†` of a Hermitian matrix. -/
noncomputable def F {κ : Type*} [Fintype κ] [DecidableEq κ] {A : Matrix κ κ ℂ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) : Matrix κ κ ℂ :=
  (hA.eigenvectorUnitary : Matrix κ κ ℂ) * Matrix.diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) *
    star (hA.eigenvectorUnitary : Matrix κ κ ℂ)

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {A : Matrix κ κ ℂ} (hA : A.IsHermitian)

lemma cfc_eq_F (f : ℝ → ℝ) : cfc f A = F hA f := by
  rw [hA.cfc_eq f]
  unfold Matrix.IsHermitian.cfc F
  rw [Unitary.conjStarAlgAut_apply]
  rfl

lemma UU : star (hA.eigenvectorUnitary : Matrix κ κ ℂ) * (hA.eigenvectorUnitary : Matrix κ κ ℂ) = 1 :=
  Unitary.star_mul_self_of_mem (hA.eigenvectorUnitary).2

lemma UU' : (hA.eigenvectorUnitary : Matrix κ κ ℂ) * star (hA.eigenvectorUnitary : Matrix κ κ ℂ) = 1 :=
  Unitary.mul_star_self_of_mem (hA.eigenvectorUnitary).2

lemma F_mul (f g : ℝ → ℝ) : F hA f * F hA g = F hA (fun x => f x * g x) := by
  unfold F
  set U := (hA.eigenvectorUnitary : Matrix κ κ ℂ)
  have h := UU hA
  calc U * diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) * star U *
        (U * diagonal (fun i => ((g (hA.eigenvalues i) : ℝ) : ℂ)) * star U)
      = U * diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) * (star U * U) *
          diagonal (fun i => ((g (hA.eigenvalues i) : ℝ) : ℂ)) * star U := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [h, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
        congr 3
        funext i
        push_cast
        ring

lemma F_id : F hA (fun x => x) = A := by
  have := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at this
  unfold F
  conv_rhs => rw [this]
  rfl

lemma F_const (c : ℝ) : F hA (fun _ => c) = (c : ℂ) • 1 := by
  unfold F
  have : Matrix.diagonal (fun _ : κ => ((c : ℝ) : ℂ)) = (c : ℂ) • 1 := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.diagonal_apply_ne _ h, h]
  rw [this, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, UU' hA]

lemma F_congr (f g : ℝ → ℝ) (h : ∀ i, f (hA.eigenvalues i) = g (hA.eigenvalues i)) :
    F hA f = F hA g := by
  unfold F
  congr 3
  funext i
  rw [h i]

lemma F_herm (f : ℝ → ℝ) : (F hA f)ᴴ = F hA f := by
  unfold F
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have : (star fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) = fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
    funext i
    simp
  rw [this]

lemma F_trace (f : ℝ → ℝ) : (F hA f).trace = ∑ i, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
  unfold F
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, UU hA, Matrix.one_mul, Matrix.trace_diagonal]

lemma F_form (f : ℝ → ℝ) (x : κ → ℂ) :
    star x ⬝ᵥ (F hA f *ᵥ x) = ∑ i, ((f (hA.eigenvalues i) * ‖(star (hA.eigenvectorUnitary : Matrix κ κ ℂ) *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) := by
  unfold F
  set U := (hA.eigenvectorUnitary : Matrix κ κ ℂ)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have hv : star x ᵥ* U = star (star U *ᵥ x) := by
    rw [Matrix.star_mulVec, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  rw [hv]
  set y := star U *ᵥ x
  unfold dotProduct
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mulVec_diagonal, Pi.star_apply]
  push_cast
  rw [Complex.star_def, mul_left_comm, Complex.conj_mul']

lemma F_psd (f : ℝ → ℝ) (hf : ∀ i, 0 ≤ f (hA.eigenvalues i)) : (F hA f).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
  · exact F_herm hA f
  · rw [F_form]
    rw [← Complex.ofReal_sum]
    exact Complex.zero_le_real.mpr (Finset.sum_nonneg (fun i _ => mul_nonneg (hf i) (sq_nonneg _)))

lemma proj_mulVec_left {κ' : Type*} [Fintype κ'] (W : Matrix κ' κ' ℂ) (v : κ' → ℂ) :
    proj (W *ᵥ v) = W * proj v * Wᴴ := by
  ext i j
  unfold proj
  simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Pi.star_apply,
    Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  ring

lemma trace_mul_proj {κ' : Type*} [Fintype κ'] (M : Matrix κ' κ' ℂ) (w : κ' → ℂ) :
    Matrix.trace (M * proj w) = star w ⬝ᵥ (M *ᵥ w) := by
  unfold Matrix.trace proj
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

lemma proj_psd {κ' : Type*} [Fintype κ'] (v : κ' → ℂ) : (proj v).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star v

lemma proj_herm' {κ' : Type*} [Fintype κ'] (v : κ' → ℂ) : (proj v)ᴴ = proj v :=
  (proj_psd v).1

lemma form_proj {κ' : Type*} [Fintype κ'] (v x : κ' → ℂ) :
    star x ⬝ᵥ (proj v *ᵥ x) = (star x ⬝ᵥ v) * (star v ⬝ᵥ x) := by
  simp only [proj, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

lemma psd_eq_BB {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (X : Matrix κ' κ' ℂ)
    (hX : X.PosSemidef) : ∃ B : Matrix κ' κ' ℂ, X = Bᴴ * B := by
  refine ⟨F hX.1 Real.sqrt, ?_⟩
  rw [F_herm, F_mul]
  conv_lhs => rw [← F_id hX.1]
  apply F_congr
  intro i
  rw [Real.mul_self_sqrt (hX.eigenvalues_nonneg i)]

lemma trace_psd_mul_nonneg {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (M X : Matrix κ' κ' ℂ)
    (hM : M.PosSemidef) (hX : X.PosSemidef) : 0 ≤ (M * X).trace.re := by
  obtain ⟨B, rfl⟩ := psd_eq_BB X hX
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have h := (hM.mul_mul_conjTranspose_same B).trace_nonneg
  exact (Complex.nonneg_iff.mp h).1

lemma cs_sum {κ' : Type*} [Fintype κ'] (a b : κ' → ℂ) :
    ‖star a ⬝ᵥ b‖ ^ 2 ≤ (star a ⬝ᵥ a).re * (star b ⬝ᵥ b).re := by
  have ha : (star a ⬝ᵥ a).re = ∑ i, ‖a i‖ ^ 2 := by
    unfold dotProduct
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
    norm_cast
  have hb : (star b ⬝ᵥ b).re = ∑ i, ‖b i‖ ^ 2 := by
    unfold dotProduct
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
    norm_cast
  rw [ha, hb]
  have h1 : ‖star a ⬝ᵥ b‖ ≤ ∑ i, ‖a i‖ * ‖b i‖ := by
    unfold dotProduct
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [norm_mul, Pi.star_apply, norm_star]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i‖) (fun i => ‖b i‖)
  calc ‖star a ⬝ᵥ b‖ ^ 2 ≤ (∑ i, ‖a i‖ * ‖b i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

section GU

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  (U : Multiplicative G →* Matrix.unitaryGroup κ ℂ) (ϕ : κ → ℂ)

/-- `W_g = U(g)` as a matrix. -/
noncomputable def Wm (g : G) : Matrix κ κ ℂ := (U (Multiplicative.ofAdd g) : Matrix κ κ ℂ)

noncomputable def phig (g : G) : κ → ℂ := Wm U g *ᵥ ϕ

noncomputable def rhoA : Matrix κ κ ℂ := ((Fintype.card G : ℂ)⁻¹) • ∑ g, proj (phig U ϕ g)

lemma Wm_unit (g : G) : (Wm U g)ᴴ * Wm U g = 1 := by
  unfold Wm
  rw [← Matrix.star_eq_conjTranspose]
  exact Unitary.star_mul_self_of_mem (U (Multiplicative.ofAdd g)).2

lemma Wm_add (g h : G) : Wm U g * Wm U h = Wm U (g + h) := by
  unfold Wm
  rw [ofAdd_add, map_mul]
  rfl

lemma rhoA_psd : (rhoA U ϕ).PosSemidef := by
  unfold rhoA
  apply Matrix.PosSemidef.smul
  · exact Matrix.posSemidef_sum _ (fun g _ => proj_psd _)
  · have : ((Fintype.card G : ℂ))⁻¹ = (((Fintype.card G : ℝ))⁻¹ : ℝ) := by push_cast; rfl
    rw [this]
    exact Complex.zero_le_real.mpr (by positivity)

lemma rhoA_conj (g : G) : Wm U g * rhoA U ϕ * (Wm U g)ᴴ = rhoA U ϕ := by
  unfold rhoA
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  have e : ∀ h : G, Wm U g * proj (phig U ϕ h) * (Wm U g)ᴴ = proj (phig U ϕ (g + h)) := by
    intro h
    rw [← proj_mulVec_left]
    unfold phig
    rw [Matrix.mulVec_mulVec, Wm_add]
  simp only [e]
  exact Fintype.sum_equiv (Equiv.addLeft g) _ _ (fun h => rfl)

lemma rhoA_comm (g : G) : Commute (rhoA U ϕ) (Wm U g) := by
  have h1 := rhoA_conj U ϕ g
  have hu : (Wm U g)ᴴ * Wm U g = 1 := Wm_unit U g
  show rhoA U ϕ * Wm U g = Wm U g * rhoA U ϕ
  calc rhoA U ϕ * Wm U g = Wm U g * rhoA U ϕ * (Wm U g)ᴴ * Wm U g := by rw [h1]
    _ = Wm U g * rhoA U ϕ * ((Wm U g)ᴴ * Wm U g) := by simp only [Matrix.mul_assoc]
    _ = Wm U g * rhoA U ϕ := by rw [hu, Matrix.mul_one]

/-- `r(x) = x^{-1/2}` on `x > 0`, `0` otherwise. -/
noncomputable def rf (x : ℝ) : ℝ := if 0 < x then (Real.sqrt x)⁻¹ else 0

/-- The support indicator. -/
noncomputable def indf (x : ℝ) : ℝ := if 0 < x then 1 else 0

lemma ev_nonneg (i : κ) : 0 ≤ (rhoA_psd U ϕ).1.eigenvalues i :=
  (rhoA_psd U ϕ).eigenvalues_nonneg i

lemma R_rho_R : F (rhoA_psd U ϕ).1 rf * rhoA U ϕ * F (rhoA_psd U ϕ).1 rf =
    F (rhoA_psd U ϕ).1 indf := by
  calc F (rhoA_psd U ϕ).1 rf * rhoA U ϕ * F (rhoA_psd U ϕ).1 rf =
      F (rhoA_psd U ϕ).1 rf * F (rhoA_psd U ϕ).1 (fun x => x) * F (rhoA_psd U ϕ).1 rf := by
        rw [F_id]
    _ = _ := ?_
  rw [F_mul, F_mul]
  apply F_congr
  intro i
  have h0 := ev_nonneg U ϕ i
  unfold rf indf
  split_ifs with h
  · have hs : Real.sqrt ((rhoA_psd U ϕ).1.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
    field_simp
    rw [Real.sq_sqrt h0]
  · simp

lemma S_R : F (rhoA_psd U ϕ).1 Real.sqrt * F (rhoA_psd U ϕ).1 rf = F (rhoA_psd U ϕ).1 indf := by
  rw [F_mul]
  apply F_congr
  intro i
  unfold rf indf
  split_ifs with h
  · have hs : Real.sqrt ((rhoA_psd U ϕ).1.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
    field_simp
  · simp

lemma R_S_R : F (rhoA_psd U ϕ).1 rf * F (rhoA_psd U ϕ).1 Real.sqrt * F (rhoA_psd U ϕ).1 rf =
    F (rhoA_psd U ϕ).1 rf := by
  rw [F_mul, F_mul]
  apply F_congr
  intro i
  unfold rf
  split_ifs with h
  · have hs : Real.sqrt ((rhoA_psd U ϕ).1.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
    field_simp
  · simp

lemma tr_R_rho : (F (rhoA_psd U ϕ).1 rf * rhoA U ϕ).trace = (F (rhoA_psd U ϕ).1 Real.sqrt).trace := by
  calc (F (rhoA_psd U ϕ).1 rf * rhoA U ϕ).trace =
      (F (rhoA_psd U ϕ).1 rf * F (rhoA_psd U ϕ).1 (fun x => x)).trace := by rw [F_id]
    _ = _ := ?_
  rw [F_mul]
  congr 1
  apply F_congr
  intro i
  have h0 := ev_nonneg U ϕ i
  unfold rf
  split_ifs with h
  · have hs : Real.sqrt ((rhoA_psd U ϕ).1.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
    field_simp
    rw [Real.sq_sqrt h0]
  · have : (rhoA_psd U ϕ).1.eigenvalues i = 0 := le_antisymm (not_lt.mp h) h0
    rw [this]
    simp

lemma rho_one_sub_P : rhoA U ϕ * (1 - F (rhoA_psd U ϕ).1 indf) = 0 := by
  have h1 : (1 : Matrix κ κ ℂ) = F (rhoA_psd U ϕ).1 (fun _ => 1) := by
    rw [F_const]; simp
  rw [h1]
  calc rhoA U ϕ * (F (rhoA_psd U ϕ).1 (fun _ => 1) - F (rhoA_psd U ϕ).1 indf) =
      F (rhoA_psd U ϕ).1 (fun x => x) * (F (rhoA_psd U ϕ).1 (fun _ => 1) - F (rhoA_psd U ϕ).1 indf) := by
        rw [F_id]
    _ = 0 := ?_
  have h2 : F (rhoA_psd U ϕ).1 (fun _ => 1) - F (rhoA_psd U ϕ).1 indf =
      F (rhoA_psd U ϕ).1 (fun x => 1 - indf x) := by
    unfold F
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    congr 3
    funext i
    push_cast
    rfl
  rw [h2, F_mul]
  have h3 : F (rhoA_psd U ϕ).1 (fun x => x * (1 - indf x)) = F (rhoA_psd U ϕ).1 (fun _ => 0) := by
    apply F_congr
    intro i
    have h0 := ev_nonneg U ϕ i
    unfold indf
    split_ifs with h
    · ring
    · have : (rhoA_psd U ϕ).1.eigenvalues i = 0 := le_antisymm (not_lt.mp h) h0
      rw [this]; ring
  rw [h3, F_const]
  simp

lemma comm_R (g : G) : F (rhoA_psd U ϕ).1 rf * Wm U g = Wm U g * F (rhoA_psd U ϕ).1 rf := by
  have h := Commute.cfc_real (rhoA_comm U ϕ g) rf
  rw [cfc_eq_F (rhoA_psd U ϕ).1] at h
  exact h

lemma star_mulVec_dot (M : Matrix κ κ ℂ) (v w : κ → ℂ) :
    star (M *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (Mᴴ *ᵥ w) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

lemma phig_R (g : G) : star (phig U ϕ g) ⬝ᵥ (F (rhoA_psd U ϕ).1 rf *ᵥ phig U ϕ g) =
    star ϕ ⬝ᵥ (F (rhoA_psd U ϕ).1 rf *ᵥ ϕ) := by
  unfold phig
  rw [star_mulVec_dot, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (Wm U g)ᴴ,
    comm_R, ← Matrix.mul_assoc, Wm_unit, Matrix.one_mul]

lemma card_ne : (Fintype.card G : ℂ) ≠ 0 := by
  have : 0 < Fintype.card G := Fintype.card_pos
  exact_mod_cast this.ne'

lemma tau_eq : star ϕ ⬝ᵥ (F (rhoA_psd U ϕ).1 rf *ᵥ ϕ) = (F (rhoA_psd U ϕ).1 Real.sqrt).trace := by
  rw [← tr_R_rho]
  have hp : ∀ g, star (phig U ϕ g) ⬝ᵥ (F (rhoA_psd U ϕ).1 rf *ᵥ phig U ϕ g) =
      star ϕ ⬝ᵥ (F (rhoA_psd U ϕ).1 rf *ᵥ ϕ) := phig_R U ϕ
  set R := F (rhoA_psd U ϕ).1 rf with hR
  have hρ : rhoA U ϕ = ((Fintype.card G : ℂ)⁻¹) • ∑ g, proj (phig U ϕ g) := rfl
  rw [hρ, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum, smul_eq_mul]
  simp only [trace_mul_proj, hp]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ card_ne,
    one_mul]

lemma P_herm : (F (rhoA_psd U ϕ).1 indf)ᴴ = F (rhoA_psd U ϕ).1 indf := F_herm _ _

lemma P_idem : F (rhoA_psd U ϕ).1 indf * F (rhoA_psd U ϕ).1 indf = F (rhoA_psd U ϕ).1 indf := by
  rw [F_mul]
  apply F_congr
  intro i
  unfold indf
  split_ifs <;> ring

lemma supp (g : G) : F (rhoA_psd U ϕ).1 indf *ᵥ phig U ϕ g = phig U ϕ g := by
  set P := F (rhoA_psd U ϕ).1 indf
  set v := (1 - P) *ᵥ phig U ϕ g with hv
  have h1 : rhoA U ϕ *ᵥ v = 0 := by
    rw [hv, Matrix.mulVec_mulVec, rho_one_sub_P, Matrix.zero_mulVec]
  have h2 : star v ⬝ᵥ (rhoA U ϕ *ᵥ v) = ((Fintype.card G : ℂ))⁻¹ *
      ∑ h, (((‖star (phig U ϕ h) ⬝ᵥ v‖ ^ 2 : ℝ)) : ℂ) := by
    rw [show rhoA U ϕ = ((Fintype.card G : ℂ)⁻¹) • ∑ g, proj (phig U ϕ g) from rfl]
    rw [Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_smul, dotProduct_sum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [form_proj, Matrix.star_dotProduct, Complex.star_def, Complex.ofReal_pow, ← Complex.conj_mul']
  rw [h1, dotProduct_zero] at h2
  have h3 : ∑ h, ‖star (phig U ϕ h) ⬝ᵥ v‖ ^ 2 = 0 := by
    have h4 : ((Fintype.card G : ℂ))⁻¹ * (((∑ h, ‖star (phig U ϕ h) ⬝ᵥ v‖ ^ 2 : ℝ)) : ℂ) = 0 := by
      rw [Complex.ofReal_sum]; exact h2.symm
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact absurd h5 (inv_ne_zero card_ne)
    · exact_mod_cast h5
  have h5 : star (phig U ϕ g) ⬝ᵥ v = 0 := by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun h _ => sq_nonneg _)).mp h3 g (Finset.mem_univ _)
    exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)
  have hQ : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, P_herm, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, P_idem]
    abel
  have h6 : star v ⬝ᵥ v = 0 := by
    rw [hv, star_mulVec_dot, Matrix.mulVec_mulVec, hQ]
    exact h5
  have h7 : v = 0 := dotProduct_star_self_eq_zero.mp h6
  rw [hv, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h7
  exact h7.symm

lemma S_psd : (F (rhoA_psd U ϕ).1 Real.sqrt).PosSemidef :=
  F_psd _ _ (fun i => Real.sqrt_nonneg _)

lemma trS_real : (F (rhoA_psd U ϕ).1 Real.sqrt).trace =
    (((F (rhoA_psd U ϕ).1 Real.sqrt).trace.re : ℝ) : ℂ) := by
  have him : (F (rhoA_psd U ϕ).1 Real.sqrt).trace.im = 0 := by
    rw [F_trace, ← Complex.ofReal_sum, Complex.ofReal_im]
  exact Complex.ext (by simp) (by simp [him])

lemma phig_R_tau (g : G) : star (phig U ϕ g) ⬝ᵥ (F (rhoA_psd U ϕ).1 rf *ᵥ phig U ϕ g) =
    (((F (rhoA_psd U ϕ).1 Real.sqrt).trace.re : ℝ) : ℂ) := by
  rw [phig_R, tau_eq]
  exact trS_real U ϕ

lemma opt_g (g : G) (M : Matrix κ κ ℂ) (hM : M.PosSemidef) :
    (star (phig U ϕ g) ⬝ᵥ (M *ᵥ phig U ϕ g)).re ≤
      (F (rhoA_psd U ϕ).1 Real.sqrt).trace.re * (M * F (rhoA_psd U ϕ).1 Real.sqrt).trace.re := by
  set S := F (rhoA_psd U ϕ).1 Real.sqrt with hS
  set R := F (rhoA_psd U ϕ).1 rf with hR
  set τ := S.trace.re with hτ
  set v := phig U ϕ g with hv
  have hSh : Sᴴ = S := F_herm _ _
  have hRh : Rᴴ = R := F_herm _ _
  -- v = S (R v)
  have hvSR : S *ᵥ (R *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, hS, hR, S_R, supp]
  obtain ⟨B, hB⟩ := psd_eq_BB S (S_psd U ϕ)
  have hcs : ∀ x, ‖star v ⬝ᵥ x‖ ^ 2 ≤ τ * (star x ⬝ᵥ (S *ᵥ x)).re := by
    intro x
    have e1 : star v ⬝ᵥ x = star (B *ᵥ (R *ᵥ v)) ⬝ᵥ (B *ᵥ x) := by
      rw [star_mulVec_dot B (R *ᵥ v) (B *ᵥ x), Matrix.mulVec_mulVec, ← hB]
      conv_lhs => rw [← hvSR]
      rw [star_mulVec_dot S (R *ᵥ v) x, hSh]
    have e2 : (star (B *ᵥ (R *ᵥ v)) ⬝ᵥ (B *ᵥ (R *ᵥ v))).re = τ := by
      rw [star_mulVec_dot, Matrix.mulVec_mulVec, ← hB, star_mulVec_dot, hRh, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, hR, hS, R_S_R, hv, phig_R_tau, Complex.ofReal_re]
    have e3 : (star (B *ᵥ x) ⬝ᵥ (B *ᵥ x)).re = (star x ⬝ᵥ (S *ᵥ x)).re := by
      rw [star_mulVec_dot, Matrix.mulVec_mulVec, ← hB]
    rw [e1, ← e2, ← e3]
    exact cs_sum _ _
  have hX : ((τ : ℂ) • S - proj v).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hSh, proj_herm',
        Complex.star_def, Complex.conj_ofReal]
    · rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        form_proj, hS, F_form]
      set a : ℝ := ∑ i, Real.sqrt ((rhoA_psd U ϕ).1.eigenvalues i) *
        ‖(star ((rhoA_psd U ϕ).1.eigenvectorUnitary : Matrix κ κ ℂ) *ᵥ x) i‖ ^ 2 with ha
      have hxa : (star x ⬝ᵥ (S *ᵥ x)).re = a := by
        rw [hS, F_form, ← Complex.ofReal_sum, Complex.ofReal_re]
      have hc := hcs x
      rw [hxa] at hc
      have e4 : (star x ⬝ᵥ v) * (star v ⬝ᵥ x) = ((‖star v ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.star_dotProduct, Complex.star_def, Complex.ofReal_pow, ← Complex.conj_mul']
      rw [e4, ← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
      exact Complex.zero_le_real.mpr (by rw [← ha]; linarith)
  have ht := trace_psd_mul_nonneg M _ hM hX
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, trace_mul_proj,
    smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at ht
  linarith

lemma one_sub_P_psd : (1 - F (rhoA_psd U ϕ).1 indf).PosSemidef := by
  have h1 : (1 : Matrix κ κ ℂ) = F (rhoA_psd U ϕ).1 (fun _ => 1) := by
    rw [F_const]; simp
  have h2 : F (rhoA_psd U ϕ).1 (fun _ => 1) - F (rhoA_psd U ϕ).1 indf =
      F (rhoA_psd U ϕ).1 (fun x => 1 - indf x) := by
    unfold F
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    congr 3
    funext i
    push_cast
    rfl
  rw [h1, h2]
  apply F_psd
  intro i
  unfold indf
  split_ifs <;> norm_num

lemma proj_smul' (c : ℂ) (v : κ → ℂ) : proj (c • v) = (c * star c) • proj v := by
  ext i j
  unfold proj
  simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, star_mul',
    Matrix.smul_apply]
  ring

lemma csq : ((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℂ) * star ((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℂ) =
    ((Fintype.card G : ℂ))⁻¹ := by
  have hs : star ((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℂ) = ((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv]
    exact Complex.conj_ofReal _
  rw [hs, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (Nat.cast_nonneg _)]
  push_cast
  rfl

lemma sum_proj_prime : ∑ g, proj (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℂ) • phig U ϕ g) = rhoA U ϕ := by
  simp only [proj_smul', csq]
  rw [← Finset.smul_sum]
  rfl

lemma invSqrt_eq : invSqrt (rhoA U ϕ) = F (rhoA_psd U ϕ).1 rf := by
  unfold invSqrt
  exact cfc_eq_F (rhoA_psd U ϕ).1 rf

lemma sqrtM_eq : sqrtM (rhoA U ϕ) = F (rhoA_psd U ϕ).1 Real.sqrt := by
  unfold sqrtM
  exact cfc_eq_F (rhoA_psd U ϕ).1 Real.sqrt

lemma pgm_eq (s : G) :
    pgm (fun g => ((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℂ) • phig U ϕ g) 0 s =
      F (rhoA_psd U ϕ).1 rf * proj (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℂ) • phig U ϕ s) *
        F (rhoA_psd U ϕ).1 rf + if s = 0 then 1 - F (rhoA_psd U ϕ).1 indf else 0 := by
  unfold pgm
  simp only
  rw [sum_proj_prime, invSqrt_eq, ← Matrix.sum_mul, ← Matrix.mul_sum, sum_proj_prime, R_rho_R]

lemma pgm_succ (g : G) :
    (star (phig U ϕ g) ⬝ᵥ (pgm (fun g => ((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℂ) • phig U ϕ g) 0 g *ᵥ
      phig U ϕ g)).re = (Fintype.card G : ℝ)⁻¹ * ((F (rhoA_psd U ϕ).1 Real.sqrt).trace.re) ^ 2 := by
  rw [pgm_eq, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  have h2 : (star (phig U ϕ g) ⬝ᵥ ((if g = 0 then 1 - F (rhoA_psd U ϕ).1 indf else 0) *ᵥ
      phig U ϕ g)).re = 0 := by
    split_ifs
    · rw [Matrix.sub_mulVec, Matrix.one_mulVec, supp, sub_self, dotProduct_zero, Complex.zero_re]
    · rw [Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re]
  rw [h2, add_zero]
  set R := F (rhoA_psd U ϕ).1 rf with hR
  set c : ℂ := ((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℂ) with hc
  set τ := (F (rhoA_psd U ϕ).1 Real.sqrt).trace.re with hτ
  have hRh : Rᴴ = R := F_herm _ _
  have hτ' : star (phig U ϕ g) ⬝ᵥ (R *ᵥ phig U ϕ g) = (τ : ℂ) := phig_R_tau U ϕ g
  have hsc : star c = c := by
    rw [hc, ← Complex.ofReal_inv]
    exact Complex.conj_ofReal _
  have e1 : star (phig U ϕ g) ⬝ᵥ ((R * proj (c • phig U ϕ g) * R) *ᵥ phig U ϕ g) =
      (c * τ) * (c * τ) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    conv_lhs => rw [← hRh]
    rw [← star_mulVec_dot, hRh, form_proj, dotProduct_smul, smul_eq_mul, star_smul, smul_dotProduct,
      smul_eq_mul, hsc, star_mulVec_dot, hRh, hτ']
  rw [e1]
  have hcc : c * c = ((((Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) := by
    have := csq (G := G)
    rw [← hc, hsc] at this
    rw [this]
    push_cast
    rfl
  have : (c * τ) * (c * τ) = (c * c) * ((τ : ℂ) ^ 2) := by ring
  rw [this, hcc, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

end GU

end L42


namespace L43

open L42 Polynomial

/-- `∑ f(Re z)` over the roots of a polynomial. -/
noncomputable def rsum (f : ℝ → ℝ) (p : ℂ[X]) : ℝ := (p.roots.map (fun z => f z.re)).sum

lemma rsum_mul (f : ℝ → ℝ) {p r : ℂ[X]} (hp : p ≠ 0) (hr : r ≠ 0) :
    rsum f (p * r) = rsum f p + rsum f r := by
  unfold rsum
  rw [Polynomial.roots_mul (mul_ne_zero hp hr), Multiset.map_add, Multiset.sum_add]

lemma rsum_X_pow (f : ℝ → ℝ) (hf : f 0 = 0) (n : ℕ) : rsum f ((X : ℂ[X]) ^ n) = 0 := by
  unfold rsum
  rw [Polynomial.roots_X_pow, Multiset.map_nsmul, Multiset.map_singleton, Multiset.sum_nsmul,
    Multiset.sum_singleton, Complex.zero_re, hf, smul_zero]

lemma eig_rsum {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (A : Matrix κ' κ' ℂ) (hA : A.IsHermitian)
    (f : ℝ → ℝ) : ∑ i, f (hA.eigenvalues i) = rsum f A.charpoly := by
  rw [rsum, hA.roots_charpoly_eq_eigenvalues]
  simp only [Multiset.map_map, Function.comp_def]
  rw [Finset.sum_eq_multiset_sum]
  congr 1

lemma eig_conj_isometry {X' Y' : Type*} [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y']
    (W : Matrix Y' X' ℂ) (hW : Wᴴ * W = 1) (B : Matrix X' X' ℂ) (hB : B.IsHermitian)
    (hH : (W * B * Wᴴ).IsHermitian) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ i, f (hH.eigenvalues i) = ∑ j, f (hB.eigenvalues j) := by
  rw [eig_rsum _ hH, eig_rsum _ hB]
  have h := Matrix.charpoly_mul_comm' W (B * Wᴴ)
  rw [Matrix.mul_assoc B, hW, Matrix.mul_one, ← Matrix.mul_assoc] at h
  have h' := congrArg (rsum f) h
  rw [rsum_mul f (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero,
    rsum_mul f (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero,
    rsum_X_pow f hf, rsum_X_pow f hf] at h'
  linarith

lemma eig_diag {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (μ : κ' → ℝ)
    (hH : (Matrix.diagonal (fun i => ((μ i : ℝ) : ℂ))).IsHermitian) (f : ℝ → ℝ) :
    ∑ i, f (hH.eigenvalues i) = ∑ i, f (μ i) := by
  rw [eig_rsum _ hH, Matrix.charpoly_diagonal, rsum, Finset.prod_eq_multiset_prod]
  have : (Finset.univ.val.map fun i => (X - C ((μ i : ℝ) : ℂ))) =
      ((Finset.univ.val.map fun i => ((μ i : ℝ) : ℂ)).map fun a => X - C a) := by
    rw [Multiset.map_map]
    rfl
  rw [this, Polynomial.roots_multiset_prod_X_sub_C, Multiset.map_map, Finset.sum_eq_multiset_sum]
  congr 1

lemma norm_omegaPow (q : ℕ) (a : ZMod q) : ‖omegaPow q a‖ = 1 := by
  unfold omegaPow
  rw [Complex.norm_exp]
  have : (2 * ↑Real.pi * Complex.I * ((a.val : ℂ) / (q : ℂ))).re = 0 := by
    simp [Complex.mul_re, Complex.div_re]
  rw [this, Real.exp_zero]

lemma omegaPow_add (q : ℕ) [NeZero q] (a b : ZMod q) :
    omegaPow q (a + b) = omegaPow q a * omegaPow q b := by
  unfold omegaPow
  rw [← Complex.exp_add, ZMod.val_add]
  set N := a.val + b.val with hNdef
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hN : (N : ℂ) = ((N % q : ℕ) : ℂ) + (q : ℂ) * ((N / q : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mod_add_div N q).symm
  have e : 2 * ↑Real.pi * Complex.I * ((a.val : ℂ) / (q : ℂ)) +
      2 * ↑Real.pi * Complex.I * ((b.val : ℂ) / (q : ℂ)) =
      2 * ↑Real.pi * Complex.I * (((N % q : ℕ) : ℂ) / (q : ℂ)) +
        ((N / q : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    have hab : (a.val : ℂ) + (b.val : ℂ) = (N : ℂ) := by rw [hNdef]; push_cast; ring
    field_simp
    linear_combination hab + hN
  rw [e, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma omegaPow_zero (q : ℕ) : omegaPow q 0 = 1 := by
  unfold omegaPow
  simp

lemma Zt_add {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q] (c c' : ι → ZMod q) (t : ℕ) :
    Zt (c + c') t = Zt c t * Zt c' t := by
  unfold Zt
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext a
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [Pi.add_apply, omegaPow_add]

lemma Zt_zero {ι : Type*} [DecidableEq ι] {q : ℕ} (t : ℕ) : Zt (0 : ι → ZMod q) t = 1 := by
  unfold Zt
  simp [omegaPow_zero]

lemma Zt_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} (c : ι → ZMod q) (t : ℕ) :
    Zt c t ∈ Matrix.unitaryGroup (Fin t → ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  unfold Zt
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext a
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', norm_prod]
  simp [norm_omegaPow]

/-- The representation `c ↦ (Z^c)^{⊗t}` of `C`. -/
noncomputable def Uhom {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q]
    (C : Submodule (ZMod q) (ι → ZMod q)) (t : ℕ) :
    Multiplicative C →* Matrix.unitaryGroup (Fin t → ι) ℂ where
  toFun m := ⟨Zt ((Multiplicative.toAdd m : C) : ι → ZMod q) t, Zt_mem _ _⟩
  map_one' := by
    apply Subtype.ext
    simp only [toAdd_one, ZeroMemClass.coe_zero]
    rw [Zt_zero]
    rfl
  map_mul' := by
    intro x y
    apply Subtype.ext
    simp only [toAdd_mul, Submodule.coe_add]
    rw [Zt_add]
    rfl

lemma plus_unit (ι : Type*) [Fintype ι] [Nonempty ι] : IsUnitVec (plusState ι) := by
  unfold IsUnitVec plusState
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have e : ‖((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℂ)‖ ^ 2 = (Fintype.card ι : ℝ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hn.le]
  simp only [e]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

lemma tensorPow_unit {κ' : Type*} [Fintype κ'] (ψ : κ' → ℂ) (hψ : IsUnitVec ψ) (k : ℕ) :
    IsUnitVec (tensorPow ψ k) := by
  unfold IsUnitVec tensorPow
  simp only [norm_prod, ← Finset.prod_pow]
  have h2 := Finset.sum_pow' (Finset.univ : Finset κ') (fun x => ‖ψ x‖ ^ 2) k
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  unfold IsUnitVec at hψ
  rw [hψ, one_pow]

lemma phig_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q]
    (C : Submodule (ZMod q) (ι → ZMod q)) (t : ℕ) (c : C) :
    phig (Uhom C t) (tensorPow (plusState ι) t) c = tensorPow (phaseState (c : ι → ZMod q)) t := by
  funext a
  unfold phig Wm
  show (Zt ((c : C) : ι → ZMod q) t *ᵥ tensorPow (plusState ι) t) a = _
  unfold Zt tensorPow plusState phaseState
  rw [Matrix.mulVec_diagonal, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  ring

lemma plus_entry {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℕ) (a b : Fin t → ι) :
    proj (tensorPow (plusState ι) t) a b = ((Fintype.card ι : ℂ) ^ t)⁻¹ := by
  unfold proj tensorPow plusState
  rw [Matrix.vecMulVec_apply, Pi.star_apply, Finset.prod_const, star_pow,
    Finset.card_univ, Fintype.card_fin, ← mul_pow]
  have h : ((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℂ) * star ((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℂ) =
      (Fintype.card ι : ℂ)⁻¹ := by
    have hs : star ((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℂ) = ((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℂ) := by
      rw [← Complex.ofReal_inv]
      exact Complex.conj_ofReal _
    rw [hs, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    push_cast
    rfl
  rw [h, inv_pow]

lemma rho_entry {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (V : Submodule (ZMod q) (ι → ZMod q)) (ℓ : ℕ) (M : Matrix (Fin ℓ) ι (ZMod q))
    (hM : IsGenMatrix M V) (t : ℕ) (a b : Fin t → ι) :
    rho V t a b = ((Fintype.card ι : ℂ) ^ t)⁻¹ *
      (if M *ᵥ (errVec a : ι → ZMod q) = M *ᵥ (errVec b : ι → ZMod q) then 1 else 0) := by
  rw [NoLowDegTest.fact_2_7, NoLowDegTest.lemma_2_9 V ℓ M hM t, Matrix.sum_apply]
  simp only [synProj, Matrix.mul_diagonal, Matrix.diagonal_mul, plus_entry]
  rw [Finset.sum_eq_single (M *ᵥ (errVec a : ι → ZMod q))]
  · by_cases h : M *ᵥ (errVec a : ι → ZMod q) = M *ᵥ (errVec b : ι → ZMod q)
    · rw [if_pos rfl, if_pos h.symm, if_pos h]
      ring
    · rw [if_pos rfl, if_neg (fun h' => h h'.symm), if_neg h]
      ring
  · intro s _ hs
    rw [if_neg (fun h => hs h.symm)]
    ring
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma rhoA_eq_rho {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (C : Submodule (ZMod q) (ι → ZMod q)) (t : ℕ) [Fintype C] [DecidableEq C] :
    rhoA (Uhom C t) (tensorPow (plusState ι) t) = rho C t := by
  unfold rhoA rho
  rw [Nat.card_eq_fintype_card]
  congr 1
  simp only [phig_eq]
  congr 1
  congr 1
  exact Subsingleton.elim _ _

/-- Syndrome counts `T_s = #{a : G e(a) = s}`. -/
noncomputable def Tcount {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) (s : Fin k → ZMod q) : ℕ :=
  (Finset.univ.filter fun a : Fin t → ι => G *ᵥ (errVec a : ι → ZMod q) = s).card

/-- The isometry `W|s⟩ = T_s^{-1/2} ∑_{G e(a) = s} |a⟩` on syndromes with `T_s > 0`. -/
noncomputable def Wsyn {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) :
    Matrix (Fin t → ι) {s : Fin k → ZMod q // 0 < Tcount G t s} ℂ :=
  fun a s => if G *ᵥ (errVec a : ι → ZMod q) = s.1 then (((Real.sqrt (Tcount G t s.1))⁻¹ : ℝ) : ℂ) else 0

lemma Wsyn_iso {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ} [NeZero q]
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) : (Wsyn G t)ᴴ * Wsyn G t = 1 := by
  ext s s'
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, Wsyn]
  by_cases hss : s = s'
  · subst hss
    rw [if_pos rfl]
    have e : ∀ a : Fin t → ι, star (if G *ᵥ (errVec a : ι → ZMod q) = s.1 then
        (((Real.sqrt (Tcount G t s.1))⁻¹ : ℝ) : ℂ) else 0) *
        (if G *ᵥ (errVec a : ι → ZMod q) = s.1 then (((Real.sqrt (Tcount G t s.1))⁻¹ : ℝ) : ℂ) else 0) =
        if G *ᵥ (errVec a : ι → ZMod q) = s.1 then ((((Tcount G t s.1 : ℝ))⁻¹ : ℝ) : ℂ) else 0 := by
      intro a
      split_ifs
      · rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt (Nat.cast_nonneg _)]
      · simp
    simp only [e]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hT : (Tcount G t s.1 : ℝ) ≠ 0 := by exact_mod_cast s.2.ne'
    have : ((Finset.univ.filter fun a : Fin t → ι => G *ᵥ (errVec a : ι → ZMod q) = s.1).card : ℂ) =
        ((Tcount G t s.1 : ℝ) : ℂ) := by
      unfold Tcount; push_cast; rfl
    rw [this, ← Complex.ofReal_mul, mul_inv_cancel₀ hT, Complex.ofReal_one]
  · rw [if_neg hss]
    apply Finset.sum_eq_zero
    intro a _
    by_cases h1 : G *ᵥ (errVec a : ι → ZMod q) = s.1
    · by_cases h2 : G *ᵥ (errVec a : ι → ZMod q) = s'.1
      · exact absurd (Subtype.ext (h1.symm.trans h2)) hss
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1]
      simp

/-- The diagonal of syndrome probabilities on `{s : T_s > 0}`. -/
noncomputable def Dsyn {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) :
    Matrix {s : Fin k → ZMod q // 0 < Tcount G t s} {s : Fin k → ZMod q // 0 < Tcount G t s} ℂ :=
  Matrix.diagonal (fun s => ((synProb G t s.1 : ℝ) : ℂ))

lemma Tcount_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) (a : Fin t → ι) :
    0 < Tcount G t (G *ᵥ (errVec a : ι → ZMod q)) :=
  Finset.card_pos.mpr ⟨a, by simp⟩

lemma rho_eq_WDW {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (C : Submodule (ZMod q) (ι → ZMod q)) (k : ℕ) (G : Matrix (Fin k) ι (ZMod q))
    (hG : IsGenMatrix G C) (t : ℕ) :
    rho C t = Wsyn G t * Dsyn G t * (Wsyn G t)ᴴ := by
  ext a b
  rw [rho_entry C k G hG t a b, Matrix.mul_apply]
  simp only [Dsyn, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  set s0 : {s : Fin k → ZMod q // 0 < Tcount G t s} :=
    ⟨G *ᵥ (errVec a : ι → ZMod q), Tcount_pos G t a⟩
  have hT : (0 : ℝ) < Tcount G t (G *ᵥ (errVec a : ι → ZMod q)) := by
    exact_mod_cast Tcount_pos G t a
  have hWa : Wsyn G t a s0 = (((Real.sqrt (Tcount G t (G *ᵥ (errVec a : ι → ZMod q))))⁻¹ : ℝ) : ℂ) := by
    simp only [Wsyn, s0]
    rw [if_pos trivial]
  have hWb : Wsyn G t b s0 = if G *ᵥ (errVec b : ι → ZMod q) = G *ᵥ (errVec a : ι → ZMod q) then
      (((Real.sqrt (Tcount G t (G *ᵥ (errVec a : ι → ZMod q))))⁻¹ : ℝ) : ℂ) else 0 := by
    simp only [Wsyn, s0]
  rw [Finset.sum_eq_single s0]
  · rw [hWa, hWb]
    have hS : synProb G t (G *ᵥ (errVec a : ι → ZMod q)) =
        (Tcount G t (G *ᵥ (errVec a : ι → ZMod q)) : ℝ) / (Fintype.card ι : ℝ) ^ t := rfl
    have hs0 : (s0 : Fin k → ZMod q) = G *ᵥ (errVec a : ι → ZMod q) := rfl
    rw [hs0]
    by_cases hab : G *ᵥ (errVec a : ι → ZMod q) = G *ᵥ (errVec b : ι → ZMod q)
    · rw [if_pos hab, if_pos hab.symm, Complex.star_def, Complex.conj_ofReal, mul_one, hS]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have hsT : Real.sqrt (Tcount G t (G *ᵥ (errVec a : ι → ZMod q))) ≠ 0 :=
        (Real.sqrt_pos.mpr hT).ne'
      have e : (Real.sqrt (Tcount G t (G *ᵥ (errVec a : ι → ZMod q))))⁻¹ *
          ((Tcount G t (G *ᵥ (errVec a : ι → ZMod q)) : ℝ) / (Fintype.card ι : ℝ) ^ t) *
          (Real.sqrt (Tcount G t (G *ᵥ (errVec a : ι → ZMod q))))⁻¹ =
          ((Fintype.card ι : ℝ) ^ t)⁻¹ := by
        have h2 := Real.sq_sqrt (le_of_lt hT)
        field_simp
        rw [h2]
      rw [e]
      push_cast
      rfl
    · rw [if_neg hab, if_neg (fun h => hab h.symm), mul_zero]
      simp
  · intro j _ hj
    have hW : Wsyn G t a j = 0 := by
      simp only [Wsyn]
      split_ifs with h
      · exact absurd (Subtype.ext h.symm) hj
      · rfl
    rw [hW]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma eig_congr {κ' : Type*} [Fintype κ'] [DecidableEq κ'] {A B : Matrix κ' κ' ℂ} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (f : ℝ → ℝ) :
    ∑ i, f (hA.eigenvalues i) = ∑ i, f (hB.eigenvalues i) := by
  subst h
  rfl

lemma Dsyn_herm {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) : (Dsyn G t).IsHermitian := by
  unfold Dsyn
  rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1
  funext s
  simp

lemma tau_formula {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : ℕ} [Fact q.Prime]
    (C : Submodule (ZMod q) (ι → ZMod q)) (k : ℕ) (G : Matrix (Fin k) ι (ZMod q))
    (hG : IsGenMatrix G C) (t : ℕ) [Fintype C] [DecidableEq C] :
    (F (rhoA_psd (Uhom C t) (tensorPow (plusState ι) t)).1 Real.sqrt).trace.re =
      ∑ s : Fin k → ZMod q, Real.sqrt (synProb G t s) := by
  rw [F_trace, ← Complex.ofReal_sum, Complex.ofReal_re]
  have hEq : rhoA (Uhom C t) (tensorPow (plusState ι) t) = Wsyn G t * Dsyn G t * (Wsyn G t)ᴴ := by
    rw [rhoA_eq_rho, rho_eq_WDW C k G hG t]
  have hH : (Wsyn G t * Dsyn G t * (Wsyn G t)ᴴ).IsHermitian := by
    rw [← hEq]; exact (rhoA_psd _ _).1
  rw [eig_congr hEq _ hH, eig_conj_isometry (Wsyn G t) (Wsyn_iso G t) (Dsyn G t) (Dsyn_herm G t) hH
    Real.sqrt Real.sqrt_zero]
  have hD : Dsyn G t = Matrix.diagonal (fun s => ((synProb G t s.1 : ℝ) : ℂ)) := rfl
  rw [eig_congr hD (Dsyn_herm G t) (by rw [← hD]; exact Dsyn_herm G t), eig_diag]
  rw [← Finset.sum_subtype (Finset.univ.filter fun s => 0 < Tcount G t s)
    (fun s => by simp) (fun s => Real.sqrt (synProb G t s))]
  apply Finset.sum_filter_of_ne
  intro s _ hs
  by_contra h0
  apply hs
  have : Tcount G t s = 0 := by omega
  unfold synProb
  rw [show (Finset.univ.filter fun a : Fin t → ι => G *ᵥ (errVec a : ι → ZMod q) = s).card =
    Tcount G t s from rfl, this]
  simp

lemma card_C {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (C : Submodule (ZMod q) (ι → ZMod q)) (k : ℕ) (G : Matrix (Fin k) ι (ZMod q))
    (hG : IsBasisRows G C) [Fintype C] : Fintype.card C = q ^ k := by
  have hfr : Module.finrank (ZMod q) C = k := by
    rw [← hG.2, finrank_span_eq_card hG.1, Fintype.card_fin]
  rw [Module.card_eq_pow_finrank (K := ZMod q) (V := C), ZMod.card, hfr]

lemma sum_T {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ} [NeZero q]
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) :
    ∑ s : Fin k → ZMod q, (Tcount G t s : ℝ) = (Fintype.card ι : ℝ) ^ t := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin t → ι)))
    (t := (Finset.univ : Finset (Fin k → ZMod q))) (f := fun a => G *ᵥ (errVec a : ι → ZMod q))
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h
  have : ∑ s : Fin k → ZMod q, (Tcount G t s : ℝ) = ((∑ s : Fin k → ZMod q, Tcount G t s : ℕ) : ℝ) := by
    push_cast; rfl
  rw [this]
  unfold Tcount
  rw [← h]
  push_cast
  rfl

lemma sum_S {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q k : ℕ} [NeZero q]
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) : ∑ s : Fin k → ZMod q, synProb G t s = 1 := by
  have hn : (0 : ℝ) < (Fintype.card ι : ℝ) ^ t := by
    have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    positivity
  have e : ∀ s, synProb G t s = (Tcount G t s : ℝ) / (Fintype.card ι : ℝ) ^ t := fun s => rfl
  simp only [e]
  rw [← Finset.sum_div, sum_T, div_self hn.ne']

lemma sumsqrt_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q k : ℕ} [NeZero q]
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) : 0 < ∑ s : Fin k → ZMod q, Real.sqrt (synProb G t s) := by
  have h1 := sum_S G t
  obtain ⟨s, hs⟩ : ∃ s, 0 < synProb G t s := by
    by_contra h
    push Not at h
    have : ∑ s : Fin k → ZMod q, synProb G t s ≤ 0 := Finset.sum_nonpos (fun s _ => h s)
    linarith
  exact Finset.sum_pos' (fun s _ => Real.sqrt_nonneg _) ⟨s, Finset.mem_univ _, Real.sqrt_pos.mpr hs⟩

lemma renyi_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : ℕ} [Fact q.Prime] {k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) :
    ((q : ℝ) ^ k)⁻¹ * (∑ s : Fin k → ZMod q, Real.sqrt (synProb G t s)) ^ 2 =
      (q : ℝ) ^ (renyiHalf q (synProb G t) - k) := by
  have hq : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hX := sumsqrt_pos G t
  unfold renyiHalf
  rw [Real.rpow_sub (by linarith), Real.rpow_natCast, mul_comm 2, Real.rpow_mul (by linarith),
    Real.rpow_logb (by linarith) (by linarith) hX]
  rw [Real.rpow_two]
  field_simp

lemma mem_dual_iff {ι : Type*} [Fintype ι] {q k : ℕ} (C : Submodule (ZMod q) (ι → ZMod q))
    (G : Matrix (Fin k) ι (ZMod q)) (hG : IsGenMatrix G C) (y : ι → ZMod q) :
    y ∈ dualCode C ↔ G *ᵥ y = 0 := by
  constructor
  · intro hy
    funext i
    exact hy (G i) (by rw [← hG]; exact Submodule.subset_span ⟨i, rfl⟩)
  · intro h c hc
    rw [← hG] at hc
    induction hc using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact congrFun h i
    | zero => simp
    | add x z _ _ hx hz => rw [add_dotProduct, hx, hz, add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]

lemma G_surj {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (C : Submodule (ZMod q) (ι → ZMod q)) (k : ℕ) (G : Matrix (Fin k) ι (ZMod q))
    (hG : IsBasisRows G C) (s : Fin k → ZMod q) : ∃ x, G *ᵥ x = s := by
  have hrank : G.rank = k := by
    have h1 : LinearIndependent (ZMod q) G.row := hG.1
    rw [h1.rank_matrix, Fintype.card_fin]
  have htop : LinearMap.range G.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hrank
  have hs : s ∈ LinearMap.range G.mulVecLin := by rw [htop]; trivial
  obtain ⟨x, hx⟩ := hs
  exact ⟨x, hx⟩

open Classical in
lemma card_dual_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (C : Submodule (ZMod q) (ι → ZMod q)) (k : ℕ) (G : Matrix (Fin k) ι (ZMod q))
    (hG : IsGenMatrix G C) :
    Nat.card (dualCode C) = (Finset.univ.filter fun y : ι → ZMod q => G *ᵥ y = 0).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  apply Finset.filter_congr
  intro y _
  exact mem_dual_iff C G hG y

lemma card_fiber {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (C : Submodule (ZMod q) (ι → ZMod q)) (k : ℕ) (G : Matrix (Fin k) ι (ZMod q))
    (hG : IsBasisRows G C) (s : Fin k → ZMod q) :
    (Finset.univ.filter fun x : ι → ZMod q => G *ᵥ x = s).card = Nat.card (dualCode C) := by
  rw [card_dual_eq C k G hG.2]
  obtain ⟨x0, hx0⟩ := G_surj C k G hG s
  apply Finset.card_nbij' (fun x => x - x0) (fun y => y + x0)
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
    rw [Matrix.mulVec_sub, hx, hx0, sub_self]
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy ⊢
    rw [Matrix.mulVec_add, hy, hx0, zero_add]
  · intro x _
    simp
  · intro y _
    simp

lemma card_dual_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (C : Submodule (ZMod q) (ι → ZMod q)) (k : ℕ) (G : Matrix (Fin k) ι (ZMod q))
    (hG : IsBasisRows G C) :
    (q : ℝ) ^ k * (Nat.card (dualCode C) : ℝ) = (Fintype.card (ι → ZMod q) : ℝ) := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (ι → ZMod q)))
    (t := (Finset.univ : Finset (Fin k → ZMod q))) (f := fun x => G *ᵥ x)
    (fun _ _ => Finset.mem_univ _)
  simp only [card_fiber C k G hG] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    smul_eq_mul] at h
  rw [Fintype.card_fun, ZMod.card]
  exact_mod_cast h.symm

open Classical in
lemma errsum {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (C : Submodule (ZMod q) (ι → ZMod q)) (k : ℕ) (G : Matrix (Fin k) ι (ZMod q))
    (hG : IsGenMatrix G C) (t : ℕ) (x : ι → ZMod q) :
    ∑ u : dualCode C, errorProb q t (x - (u : ι → ZMod q)) = synProb G t (G *ᵥ x) := by
  unfold errorProb synProb
  rw [← Finset.sum_div]
  congr 1
  have key : ∀ a : Fin t → ι, (∑ u : dualCode C,
      if (errVec a : ι → ZMod q) = x - (u : ι → ZMod q) then (1 : ℝ) else 0) =
      if G *ᵥ (errVec a : ι → ZMod q) = G *ᵥ x then 1 else 0 := by
    intro a
    by_cases h : x - (errVec a : ι → ZMod q) ∈ dualCode C
    · have hG' : G *ᵥ (errVec a : ι → ZMod q) = G *ᵥ x := by
        have := (mem_dual_iff C G hG _).mp h
        rw [Matrix.mulVec_sub, sub_eq_zero] at this
        exact this.symm
      rw [if_pos hG', Finset.sum_eq_single ⟨x - (errVec a : ι → ZMod q), h⟩]
      · simp
      · intro u _ hu
        rw [if_neg]
        intro h2
        apply hu
        apply Subtype.ext
        simp only
        rw [h2]
        abel
      · intro h3; exact absurd (Finset.mem_univ _) h3
    · have hG' : ¬ G *ᵥ (errVec a : ι → ZMod q) = G *ᵥ x := by
        intro h2
        apply h
        rw [mem_dual_iff C G hG, Matrix.mulVec_sub, h2, sub_self]
      rw [if_neg hG']
      apply Finset.sum_eq_zero
      intro u _
      rw [if_neg]
      intro h2
      apply h
      rw [h2, sub_sub_cancel]
      exact u.2
  have e1 : ∀ u : dualCode C, ((Finset.univ.filter fun a : Fin t → ι =>
      (errVec a : ι → ZMod q) = x - (u : ι → ZMod q)).card : ℝ) =
      ∑ a : Fin t → ι, if (errVec a : ι → ZMod q) = x - (u : ι → ZMod q) then (1 : ℝ) else 0 := by
    intro u
    rw [Finset.sum_boole]
  simp only [e1]
  rw [Finset.sum_comm]
  simp only [key]
  rw [Finset.sum_boole]

lemma bhatt_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (C : Submodule (ZMod q) (ι → ZMod q)) (k : ℕ) (G : Matrix (Fin k) ι (ZMod q))
    (hG : IsBasisRows G C) (t : ℕ) :
    bhatt (dualPlusErrLaw C t) uniformLaw ^ 2 =
      ((q : ℝ) ^ k)⁻¹ * (∑ s : Fin k → ZMod q, Real.sqrt (synProb G t s)) ^ 2 := by
  unfold bhatt
  have hP : ∀ x, dualPlusErrLaw C t x = (Nat.card (dualCode C) : ℝ)⁻¹ * synProb G t (G *ᵥ x) := by
    intro x
    unfold dualPlusErrLaw
    rw [errsum C k G hG.2 t x]
  have hQ : ∀ x : ι → ZMod q, (uniformLaw x : ℝ) = ((Fintype.card (ι → ZMod q) : ℝ))⁻¹ :=
    fun x => rfl
  simp only [hP, hQ]
  have hDN := card_dual_mul C k G hG
  set D := (Nat.card (dualCode C) : ℝ) with hDdef
  set N := (Fintype.card (ι → ZMod q) : ℝ) with hNdef
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hD : 0 < D := by
    have : 0 < Nat.card (dualCode C) := Nat.card_pos
    rw [hDdef]; exact_mod_cast this
  have hN : 0 < N := by rw [← hDN]; positivity
  have e1 : ∀ x : ι → ZMod q, Real.sqrt (D⁻¹ * synProb G t (G *ᵥ x) * N⁻¹) =
      Real.sqrt (D⁻¹ * N⁻¹) * Real.sqrt (synProb G t (G *ᵥ x)) := by
    intro x
    rw [show D⁻¹ * synProb G t (G *ᵥ x) * N⁻¹ = (D⁻¹ * N⁻¹) * synProb G t (G *ᵥ x) by ring,
      Real.sqrt_mul (by positivity)]
  simp only [e1]
  rw [← Finset.mul_sum]
  have e2 : ∑ x : ι → ZMod q, Real.sqrt (synProb G t (G *ᵥ x)) =
      D * ∑ s : Fin k → ZMod q, Real.sqrt (synProb G t s) := by
    rw [← Finset.sum_fiberwise' Finset.univ (fun x => G *ᵥ x) (fun s => Real.sqrt (synProb G t s)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Finset.sum_const, nsmul_eq_mul, card_fiber C k G hG s]
  rw [e2, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← hDN]
  field_simp

end L43


open L42 L43 in
open Classical in
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : ℕ} [Fact q.Prime]
    (C : Submodule (ZMod q) (ι → ZMod q)) (k : ℕ) (G : Matrix (Fin k) ι (ZMod q))
    (hG : IsBasisRows G C) (t : ℕ) :
    let ψ : C → (Fin t → ι) → ℂ := fun c => tensorPow (phaseState (c : ι → ZMod q)) t
    let val : ℝ := (q : ℝ) ^ (renyiHalf q (synProb G t) - k)
    let PGM := pgm (fun c : C => ((Real.sqrt (Nat.card C : ℝ))⁻¹ : ℂ) • ψ c) 0
    -- (i)
    (IsPOVM PGM ∧ ∀ c : C, succProb PGM c (ψ c) = val) ∧
    -- (ii)
    ((∀ M : C → Matrix (Fin t → ι) (Fin t → ι) ℂ, IsPOVM M → ∃ c : C, succProb M c (ψ c) ≤ val) ∧
      ∃ M : C → Matrix (Fin t → ι) (Fin t → ι) ℂ, IsPOVM M ∧ ∀ c : C, val ≤ succProb M c (ψ c)) ∧
    -- (iii)
    ∀ δ : ℝ, δ < 1 →
      ((∃ M : C → Matrix (Fin t → ι) (Fin t → ι) ℂ, IsPOVM M ∧
          ∀ c : C, 1 - δ ≤ succProb M c (ψ c)) ↔
        (k : ℝ) + Real.logb q (1 - δ) ≤ renyiHalf q (synProb G t)) := by
  intro ψ val PGM
  have hψ : ∀ c, ψ c = phig (Uhom C t) (tensorPow (plusState ι) t) c := fun c => (phig_eq C t c).symm
  have hcard : (Nat.card C : ℝ) = (Fintype.card C : ℝ) := by rw [Nat.card_eq_fintype_card]
  have hτ := tau_formula C k G hG.2 t
  set τ := (F (rhoA_psd (Uhom C t) (tensorPow (plusState ι) t)).1 Real.sqrt).trace.re with hτdef
  have hval : val = (Fintype.card C : ℝ)⁻¹ * τ ^ 2 := by
    show (q : ℝ) ^ (renyiHalf q (synProb G t) - k) = _
    rw [← renyi_eq G t, card_C C k G hG, hτ]
    push_cast
    rfl
  have hPGM : PGM = pgm (fun c : C => ((Real.sqrt (Fintype.card C : ℝ))⁻¹ : ℂ) •
      phig (Uhom C t) (tensorPow (plusState ι) t) c) 0 := by
    show pgm (fun c : C => ((Real.sqrt (Nat.card C : ℝ))⁻¹ : ℂ) • ψ c) 0 = _
    rw [hcard]
    simp only [hψ]
  have hcpos : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  -- the PGM is a POVM
  have hPOVM : IsPOVM PGM := by
    rw [hPGM]
    constructor
    · intro s
      rw [pgm_eq]
      apply Matrix.PosSemidef.add
      · have := (proj_psd (((Real.sqrt (Fintype.card C : ℝ))⁻¹ : ℂ) •
            phig (Uhom C t) (tensorPow (plusState ι) t) s)).conjTranspose_mul_mul_same
            (F (rhoA_psd (Uhom C t) (tensorPow (plusState ι) t)).1 rf)
        rwa [F_herm] at this
      · split_ifs
        · exact one_sub_P_psd _ _
        · exact Matrix.PosSemidef.zero
    · simp only [pgm_eq]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), ← Matrix.sum_mul,
        ← Matrix.mul_sum, sum_proj_prime, R_rho_R]
      abel
  -- every element of the PGM succeeds with probability `val`
  have hsucc : ∀ c : C, succProb PGM c (ψ c) = val := by
    intro c
    rw [hPGM, hval]
    simp only [succProb, hψ]
    exact pgm_succ _ _ c
  -- every POVM has average success at most `val`
  have havg : ∀ M : C → Matrix (Fin t → ι) (Fin t → ι) ℂ, IsPOVM M →
      ∑ c, succProb M c (ψ c) ≤ (Fintype.card C : ℝ) * val := by
    intro M hM
    rw [hval, ← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]
    simp only [succProb, hψ]
    calc ∑ c, (star (phig (Uhom C t) (tensorPow (plusState ι) t) c) ⬝ᵥ
          (M c *ᵥ phig (Uhom C t) (tensorPow (plusState ι) t) c)).re ≤
        ∑ c, τ * (M c * F (rhoA_psd (Uhom C t) (tensorPow (plusState ι) t)).1 Real.sqrt).trace.re :=
          Finset.sum_le_sum (fun c _ => opt_g _ _ c (M c) (hM.1 c))
      _ = τ * ((∑ c, M c) * F (rhoA_psd (Uhom C t) (tensorPow (plusState ι) t)).1 Real.sqrt).trace.re := by
          rw [← Finset.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      _ = τ ^ 2 := by rw [hM.2, Matrix.one_mul, sq]
  have hworst : ∀ M : C → Matrix (Fin t → ι) (Fin t → ι) ℂ, IsPOVM M →
      ∃ c : C, succProb M c (ψ c) ≤ val := by
    intro M hM
    have h := havg M hM
    have h2 : ∑ c, succProb M c (ψ c) ≤ ∑ _c : C, val := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact h
    obtain ⟨c, _, hc⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h2
    exact ⟨c, hc⟩
  have hq : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  refine ⟨⟨hPOVM, hsucc⟩, ⟨hworst, ⟨PGM, hPOVM, fun c => le_of_eq (hsucc c).symm⟩⟩, ?_⟩
  intro δ hδ
  have hδ' : 0 < 1 - δ := by linarith
  constructor
  · rintro ⟨M, hM, hMc⟩
    obtain ⟨c, hc⟩ := hworst M hM
    have h1 : 1 - δ ≤ val := (hMc c).trans hc
    have h2 : Real.logb q (1 - δ) ≤ Real.logb q val := Real.logb_le_logb_of_le hq hδ' h1
    have h3 : Real.logb q val = renyiHalf q (synProb G t) - k := by
      show Real.logb q ((q : ℝ) ^ (renyiHalf q (synProb G t) - k)) = _
      rw [Real.logb_rpow (by linarith) (by linarith)]
    linarith
  · intro h
    refine ⟨PGM, hPOVM, fun c => ?_⟩
    rw [hsucc c]
    have h1 : Real.logb q (1 - δ) ≤ renyiHalf q (synProb G t) - k := by linarith
    calc 1 - δ = (q : ℝ) ^ (Real.logb q (1 - δ)) := (Real.rpow_logb (by linarith) (by linarith) hδ').symm
      _ ≤ (q : ℝ) ^ (renyiHalf q (synProb G t) - k) := Real.rpow_le_rpow_of_exponent_le hq.le h1
