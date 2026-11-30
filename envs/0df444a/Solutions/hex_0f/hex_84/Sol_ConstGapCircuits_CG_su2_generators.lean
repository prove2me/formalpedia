-- Prove2me | solution 1 for ConstGapCircuits.CG.su2_generators
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:19:36.213357+00:00
-- url     : https://prove2.me/submissions/2485a6ce-aa2c-4ccc-9dce-bb94b845fb89

import Theorems.hex_ba.hex_f1.Thm_LieTrotter_trotter_product
import Theorems.hex_7e.hex_43.Thm_GlobalTheory_T_matrix_oneParameterGroup_eq_exp_of_continuous
import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks
import Theorems.hex_a2.hex_3d.Thm_ConstGapCircuits_CG_pauli_anticomm
import Theorems.hex_a8.hex_ba.Thm_ConstGapCircuits_CG_subgroupProjector_spec
import Theorems.hex_96.hex_78.Thm_ConstGapCircuits_CG_circleTheta_fixed

open scoped Matrix.Norms.L2Operator
noncomputable section
namespace SU2APriv
open NormedSpace

section Gen
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

lemma deriv_exp_neg (X : A) (s : ℝ) :
    HasDerivAt (fun u : ℝ => exp (u • -X)) (exp (s • -X) * -X) s :=
  hasDerivAt_exp_smul_const (-X) s

lemma exp_add_comm' {x y : A} (h : Commute x y) : exp (x + y) = exp x * exp y :=
  exp_add_of_commute_of_mem_ball (𝕂 := ℝ) h ((expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _)
    ((expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _)

lemma exp_smul_mul_neg (X : A) (t : ℝ) : exp (t • X) * exp (t • -X) = 1 := by
  rw [← exp_add_comm']
  · simp
  · exact ((Commute.refl X).neg_right.smul_right t).smul_left t

lemma ode_exp (f : ℝ → A) (X : A) (h0 : f 0 = 1) (hd : ∀ t, HasDerivAt f (f t * X) t) (t : ℝ) :
    f t = exp (t • X) := by
  have hg : ∀ s, HasDerivAt (fun u => f u * exp (u • -X)) 0 s := by
    intro s
    have := (hd s).mul (deriv_exp_neg X s)
    refine this.congr_deriv ?_
    have hc : X * exp (s • -X) = exp (s • -X) * X :=
      (((Commute.refl X).neg_right.smul_right s).exp_right).eq
    rw [mul_assoc, hc, mul_neg, mul_neg, add_neg_cancel]
  have hconst := is_const_of_deriv_eq_zero (f := fun u => f u * exp (u • -X))
    (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0
  simp only [h0, zero_smul, exp_zero, one_mul] at hconst
  calc f t = f t * (exp (t • -X) * exp (t • X)) := by
          rw [show exp (t • -X) * exp (t • X) = 1 by
            have := exp_smul_mul_neg (-X) t; simpa using this]; simp
    _ = exp (t • X) := by rw [← mul_assoc, hconst, one_mul]

lemma gen_unique {X Y : A} (h : ∀ t : ℝ, exp (t • X) = exp (t • Y)) : X = Y := by
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) Y 0
  have hf : (fun u : ℝ => exp (u • X)) = fun u => exp (u • Y) := funext h
  rw [hf] at h1
  have := h1.unique h2
  simpa using this

lemma gen_conj {X Y a b : A} (h : ∀ t : ℝ, exp (t • Y) = a * exp (t • X) * b) : Y = a * X * b := by
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) Y 0
  have h2 := ((hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0).const_mul a).mul_const b
  have hf : (fun u : ℝ => exp (u • Y)) = fun u => a * exp (u • X) * b := funext h
  rw [hf] at h1
  have := h1.unique h2
  simpa [mul_assoc] using this

lemma fixed_iff {X b : A} : (∀ t : ℝ, exp (t • X) * b = b) ↔ X * b = 0 := by
  constructor
  · intro h
    have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0).mul_const b
    have hf : (fun u : ℝ => exp (u • X) * b) = fun _ => b := funext h
    rw [hf] at h1
    have := h1.unique (hasDerivAt_const (0:ℝ) b)
    simpa using this
  · intro h t
    have hg : ∀ s, HasDerivAt (fun u : ℝ => exp (u • X) * b) 0 s := by
      intro s
      have := (hasDerivAt_exp_smul_const (𝕂 := ℝ) X s).mul_const b
      refine this.congr_deriv ?_; rw [mul_assoc, h, mul_zero]
    have := is_const_of_deriv_eq_zero (f := fun u : ℝ => exp (u • X) * b)
      (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0
    simpa using this

lemma deriv_conj (X Y : A) :
    HasDerivAt (fun s : ℝ => exp (s • X) * Y * exp (s • -X)) (X * Y - Y * X) 0 := by
  have := ((hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0).mul_const Y).mul (deriv_exp_neg X 0)
  refine this.congr_deriv ?_
  simp [sub_eq_add_neg]

end Gen

open ConstGapCircuits

section Rot
variable {n : ℕ}

def rotR (S : Mat n) (θ : ℝ) : Mat n := Real.cos θ • (1 : Mat n) + Real.sin θ • (Complex.I • S)

lemma rotation_eq (p : Fin n → Fin 4) (θ : ℝ) : ConstGapCircuits.rotation p θ = rotR (pauli p) θ := by
  unfold ConstGapCircuits.rotation rotR
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) (Real.cos θ), RCLike.real_smul_eq_coe_smul (K := ℂ) (Real.sin θ),
    smul_smul, mul_comm]
  rfl

structure PL (n : ℕ) where
  S : Mat n
  T : Mat n
  sq : S * S = 1
  herm : star S = S
  tsq : T * T = 1
  anti : S * T = -(T * S)

lemma Z_sq (S : Mat n) (h : S * S = 1) : (Complex.I • S) * (Complex.I • S) = -1 := by
  rw [smul_mul_smul_comm, h, Complex.I_mul_I, neg_one_smul]

lemma rotR_add (S : Mat n) (h : S * S = 1) (a b : ℝ) : rotR S a * rotR S b = rotR S (a + b) := by
  unfold rotR
  have hZ := Z_sq S h
  set Z := Complex.I • S
  rw [Real.cos_add, Real.sin_add]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hZ]
  module

lemma rotR_zero (S : Mat n) : rotR S 0 = 1 := by simp [rotR]

lemma rotR_neg (S : Mat n) (θ : ℝ) : rotR (-S) θ = rotR S (-θ) := by
  simp [rotR, Real.cos_neg, Real.sin_neg, smul_neg, neg_smul]

lemma star_rotR (S : Mat n) (h : star S = S) (θ : ℝ) : star (rotR S θ) = rotR S (-θ) := by
  unfold rotR
  rw [star_add, star_smul, star_smul, star_one, star_smul, h, Real.cos_neg, Real.sin_neg]
  simp [Complex.conj_I, neg_smul, smul_neg]

lemma rotR_mul_star (x : PL n) (θ : ℝ) : rotR x.S θ * star (rotR x.S θ) = 1 := by
  rw [star_rotR x.S x.herm, rotR_add x.S x.sq, add_neg_cancel, rotR_zero]

lemma T_conj (x : PL n) (θ : ℝ) : x.T * rotR x.S θ * x.T = rotR x.S (-θ) := by
  have hTST : x.T * x.S * x.T = -x.S := by
    rw [mul_assoc, x.anti, mul_neg, ← mul_assoc, x.tsq, one_mul]
  unfold rotR
  rw [Real.cos_neg, Real.sin_neg]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, x.tsq, hTST, smul_neg, neg_smul]

lemma det_rotR_sq (x : PL n) (θ : ℝ) : (rotR x.S θ).det ^ 2 = 1 := by
  have h1 : (rotR x.S θ).det * (rotR x.S (-θ)).det = 1 := by
    rw [← Matrix.det_mul, rotR_add x.S x.sq, add_neg_cancel, rotR_zero, Matrix.det_one]
  have h2 : (rotR x.S (-θ)).det = (rotR x.S θ).det := by
    rw [← T_conj x θ, Matrix.det_mul, Matrix.det_mul]
    have : x.T.det * x.T.det = 1 := by rw [← Matrix.det_mul, x.tsq, Matrix.det_one]
    linear_combination (rotR x.S θ).det * this
  rw [h2] at h1; linear_combination h1

lemma det_rotR (x : PL n) (θ : ℝ) : (rotR x.S θ).det = 1 := by
  have : rotR x.S θ = rotR x.S (θ / 2) * rotR x.S (θ / 2) := by rw [rotR_add x.S x.sq]; ring_nf
  rw [this, Matrix.det_mul, ← sq, det_rotR_sq]

lemma rotR_mem (x : PL n) (θ : ℝ) : rotR x.S θ ∈ Matrix.specialUnitaryGroup (Qubits n) ℂ :=
  Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr (rotR_mul_star x θ), det_rotR x θ⟩

def rotSU (x : PL n) (θ : ℝ) : SU n := ⟨rotR x.S θ, rotR_mem x θ⟩

lemma rotSU_add (x : PL n) (a b : ℝ) : rotSU x (a + b) = rotSU x a * rotSU x b :=
  Subtype.ext (rotR_add x.S x.sq a b).symm

lemma rotSU_zero (x : PL n) : rotSU x 0 = 1 := Subtype.ext (rotR_zero x.S)

lemma continuous_rotR (S : Mat n) : Continuous (rotR S) :=
  (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)

lemma continuous_rotSU (x : PL n) : Continuous (rotSU x) :=
  (continuous_rotR x.S).subtype_mk _

lemma rotR_exp (S : Mat n) (h : S * S = 1) (θ : ℝ) : rotR S θ = exp (θ • (Complex.I • S)) := by
  refine ode_exp (rotR S) _ (rotR_zero S) (fun t => ?_) θ
  have hZ := Z_sq S h
  have hd : HasDerivAt (rotR S) (-Real.sin t • (1 : Mat n) + Real.cos t • (Complex.I • S)) t :=
    ((Real.hasDerivAt_cos t).smul_const _).add ((Real.hasDerivAt_sin t).smul_const _)
  refine hd.congr_deriv ?_
  unfold rotR
  simp only [add_mul, smul_mul_assoc, one_mul, hZ]
  module

end Rot

section Rep
variable {n : ℕ} (ρ : UnitaryRep (SU n))

def phi (x : PL n) (θ : ℝ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ :=
  (ρ.hom (rotSU x θ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)

lemma phi_cont (x : PL n) : Continuous (phi ρ x) :=
  continuous_subtype_val.comp (ρ.continuous_hom.comp (continuous_rotSU x))

lemma phi_zero (x : PL n) : phi ρ x 0 = 1 := by simp [phi, rotSU_zero]

lemma phi_add (x : PL n) (a b : ℝ) : phi ρ x (a + b) = phi ρ x a * phi ρ x b := by
  simp [phi, rotSU_add]

lemma gen_ex (x : PL n) : ∃ Y : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ, ∀ t : ℝ, phi ρ x t = exp (t • Y) :=
  GlobalTheory.T.matrix_oneParameterGroup_eq_exp_of_continuous (phi ρ x) (phi_cont ρ x) (phi_zero ρ x)
    (phi_add ρ x)

def gen (x : PL n) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ := Classical.choose (gen_ex ρ x)

lemma gen_spec (x : PL n) (t : ℝ) : phi ρ x t = exp (t • gen ρ x) := Classical.choose_spec (gen_ex ρ x) t

lemma gen_eq (x : PL n) {Y : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ} (h : ∀ t : ℝ, phi ρ x t = exp (t • Y)) :
    gen ρ x = Y :=
  gen_unique (fun t => (gen_spec ρ x t).symm.trans (h t))

lemma unit_mul_star (g : SU n) :
    (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) * star (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (ρ.hom g).2

lemma unit_star_mul (g : SU n) :
    star (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) * (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (ρ.hom g).2

lemma star_phi (x : PL n) (t : ℝ) : star (phi ρ x t) = phi ρ x (-t) := by
  calc star (phi ρ x t) = star (phi ρ x t) * (phi ρ x t * phi ρ x (-t)) := by
        rw [← phi_add, add_neg_cancel, phi_zero, mul_one]
    _ = phi ρ x (-t) := by rw [← mul_assoc]; unfold phi; rw [unit_star_mul, one_mul]

lemma gen_skew (x : PL n) : star (gen ρ x) = -gen ρ x := by
  apply gen_unique (A := Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)
  intro t
  have h1 : exp (t • star (gen ρ x)) = star (exp (t • gen ρ x)) := by
    rw [star_exp, star_smul, star_trivial t]
  rw [h1, ← gen_spec, star_phi, gen_spec, neg_smul, smul_neg]

lemma gen_S (x y : PL n) (h : x.S = y.S) : gen ρ x = gen ρ y := by
  apply gen_eq; intro t
  rw [← gen_spec]
  have : rotSU x t = rotSU y t := Subtype.ext (by show rotR x.S t = rotR y.S t; rw [h])
  simp only [phi, this]

lemma gen_conj' (x y : PL n) (g : SU n) (hc : (g : Mat n) * x.S = y.S * (g : Mat n)) :
    gen ρ y = (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) * gen ρ x *
      star (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) := by
  have hm : ∀ t, g * rotSU x t = rotSU y t * g := fun t => Subtype.ext (by
    show (g : Mat n) * rotR x.S t = rotR y.S t * g
    unfold rotR
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hc])
  apply gen_conj
  intro t
  rw [← gen_spec, ← gen_spec]
  have h2 : (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) * phi ρ x t = phi ρ y t * (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) := by
    have := congrArg (fun k => (ρ.hom k : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) (hm t)
    simpa [phi] using this
  calc phi ρ y t = phi ρ y t * (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) * star (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) := by
        rw [mul_assoc, unit_mul_star, mul_one]
    _ = _ := by rw [← h2]

lemma gen_lin (x1 x2 y : PL n) (a b : ℝ) (hy : y.S = a • x1.S + b • x2.S) :
    gen ρ y = a • gen ρ x1 + b • gen ρ x2 := by
  rcases Nat.eq_zero_or_pos ρ.dim with hd | hd
  · ext i; exact absurd i.2 (by omega)
  have : Nonempty (Fin ρ.dim) := ⟨⟨0, hd⟩⟩
  apply gen_eq; intro t
  let u : ℕ → SU n := fun m => rotSU x1 ((m : ℝ)⁻¹ * (a * t)) * rotSU x2 ((m : ℝ)⁻¹ * (b * t))
  have hT1 := LieTrotter.trotter_product ((a * t) • (Complex.I • x1.S)) ((b * t) • (Complex.I • x2.S))
  have key1 : ∀ m : ℕ, ((u m ^ m : SU n) : Mat n) =
      (exp ((m : ℝ)⁻¹ • ((a * t) • (Complex.I • x1.S))) * exp ((m : ℝ)⁻¹ • ((b * t) • (Complex.I • x2.S)))) ^ m := by
    intro m
    simp only [u, SubmonoidClass.coe_pow, Submonoid.coe_mul]
    show (rotR x1.S _ * rotR x2.S _) ^ m = _
    rw [rotR_exp x1.S x1.sq, rotR_exp x2.S x2.sq, smul_smul, smul_smul]
  have lim1 : exp ((a * t) • (Complex.I • x1.S) + (b * t) • (Complex.I • x2.S)) = rotR y.S t := by
    rw [rotR_exp y.S y.sq, hy]
    congr 1
    rw [smul_add, smul_add, smul_comm Complex.I a, smul_comm Complex.I b, smul_smul, smul_smul, mul_comm t a,
      mul_comm t b]
  have hSU : Filter.Tendsto (fun m => u m ^ m) Filter.atTop (nhds (rotSU y t)) := by
    rw [tendsto_subtype_rng]
    show Filter.Tendsto (fun m => ((u m ^ m : SU n) : Mat n)) Filter.atTop (nhds (rotR y.S t))
    simp only [key1]; rw [← lim1]; exact hT1
  have hR : Filter.Tendsto (fun m => (ρ.hom (u m ^ m) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) Filter.atTop
      (nhds (phi ρ y t)) :=
    ((continuous_subtype_val.comp ρ.continuous_hom).tendsto _).comp hSU
  have key2 : ∀ m : ℕ, (ρ.hom (u m ^ m) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) =
      (exp ((m : ℝ)⁻¹ • ((a * t) • gen ρ x1)) * exp ((m : ℝ)⁻¹ • ((b * t) • gen ρ x2))) ^ m := by
    intro m
    simp only [u, map_pow, map_mul, SubmonoidClass.coe_pow, Submonoid.coe_mul]
    show (phi ρ x1 _ * phi ρ x2 _) ^ m = _
    rw [gen_spec, gen_spec, smul_smul, smul_smul]
  have hT2 := LieTrotter.trotter_product ((a * t) • gen ρ x1) ((b * t) • gen ρ x2)
  simp only [← key2] at hT2
  rw [tendsto_nhds_unique hR hT2]
  congr 1
  module

lemma mulVec_eq_iff {d : ℕ} (F : Matrix (Fin d) (Fin d) ℂ) (v w : Fin d → ℂ) :
    F.mulVec v = w ↔ F * Matrix.of (fun i (_ : Fin d) => v i) = Matrix.of (fun i (_ : Fin d) => w i) := by
  constructor
  · intro h; ext i j; simp [Matrix.mul_apply, ← h, Matrix.mulVec, dotProduct]
  · intro h; funext i; have := congrFun (congrFun h i) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this

lemma fixed_vec {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    (∀ t : ℝ, (exp (t • X)).mulVec v = v) ↔ X.mulVec v = 0 := by
  have h0 : (Matrix.of fun i (_ : Fin d) => (0 : Fin d → ℂ) i) = 0 := by ext; simp
  rw [mulVec_eq_iff X v 0, h0]
  simp_rw [mulVec_eq_iff _ v v]
  exact fixed_iff

end Rep
end SU2APriv


open scoped Matrix.Norms.L2Operator
open scoped ComplexOrder
noncomputable section
namespace SU2APriv
open ConstGapCircuits NormedSpace

section Alg
variable {n : ℕ}

lemma intertwine_anti (P S : Mat n) (h : P * S = -(S * P)) (θ : ℝ) :
    rotR P θ * S = S * rotR P (-θ) := by
  unfold rotR; rw [Real.cos_neg, Real.sin_neg]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h, smul_neg, neg_smul, mul_neg]

lemma quat_rels {R : Type*} [Ring R] (a b : R) (ha : a * a = -1) (hb : b * b = -1) (hba : b * a = -(a * b)) :
    (1 - a) * (1 - b) * a = b * ((1 - a) * (1 - b)) ∧
    (1 - a) * (1 - b) * b = (-(a * b)) * ((1 - a) * (1 - b)) ∧
    (1 - a) * (1 - b) * (-(a * b)) = a * ((1 - a) * (1 - b)) := by
  have ha' : ∀ X, a * (a * X) = -X := by intro X; rw [← mul_assoc, ha, neg_one_mul]
  have hb' : ∀ X, b * (b * X) = -X := by intro X; rw [← mul_assoc, hb, neg_one_mul]
  have hba' : ∀ X, b * (a * X) = -(a * (b * X)) := by intro X; rw [← mul_assoc, hba, neg_mul, mul_assoc]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [sub_mul, mul_sub, one_mul, mul_one, neg_mul, mul_neg, mul_assoc, ha, hb, hba, ha', hba', neg_neg] <;>
    abel

lemma rot_quarter (S : Mat n) : rotR S (-(Real.pi / 4)) = (Real.sqrt 2 / 2) • (1 - Complex.I • S) := by
  unfold rotR
  rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  module

lemma conj_scale (W z z' : Mat n) (c : ℝ) (μ : ℂ) (h : W * z = z' * W) :
    (c • W) * (μ • z) = (μ • z') * (c • W) := by
  simp only [smul_mul_assoc, mul_smul_comm, h]
  rw [smul_comm]

lemma negI_I (S : Mat n) : (-Complex.I) • (Complex.I • S) = S := by
  rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

lemma one_ne_neg_one_mat : (1 : Mat n) ≠ -1 := by
  intro h
  have := congrFun (congrFun h (fun _ => 0)) (fun _ => 0)
  simp at this
  norm_num at this

end Alg

lemma comm_conj {d : ℕ} (U a b : Matrix (Fin d) (Fin d) ℂ) (hU : star U * U = 1) :
    U * (a * b - b * a) * star U = (U * a * star U) * (U * b * star U) - (U * b * star U) * (U * a * star U) := by
  have e : ∀ x y : Matrix (Fin d) (Fin d) ℂ, (U * x * star U) * (U * y * star U) = U * (x * y) * star U := by
    intro x y
    calc (U * x * star U) * (U * y * star U) = U * x * (star U * U) * y * star U := by noncomm_ring
      _ = U * (x * y) * star U := by rw [hU, mul_one]; noncomm_ring
  rw [e, e]; noncomm_ring

end SU2APriv

open ConstGapCircuits SU2APriv NormedSpace

theorem solution (n : ℕ) (hn : 1 ≤ n) (ρ : UnitaryRep (SU n))
    (p q : Fin n → Fin 4) (hpq : CG.anti p q) :
    ∃ A B C U : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ,
      A.IsHermitian ∧ B.IsHermitian ∧ C.IsHermitian ∧
      A * B - B * A = (2 * Complex.I) • C ∧ B * C - C * B = (2 * Complex.I) • A ∧
      C * A - A * C = (2 * Complex.I) • B ∧
      U ∈ Matrix.unitaryGroup (Fin ρ.dim) ℂ ∧
      U * A * star U = B ∧ U * B * star U = C ∧ U * C * star U = A ∧
      (∀ v, Matrix.mulVec (subgroupProjector (thetaSubgroup (MonoidHom.id (SU n)) circleAngles p) ρ) v = v ↔
        Matrix.mulVec A v = 0) ∧
      (∀ v, Matrix.mulVec (subgroupProjector (thetaSubgroup (MonoidHom.id (SU n)) circleAngles q) ρ) v = v ↔
        Matrix.mulVec B v = 0) ∧
      (∀ v, Matrix.mulVec (subgroupProjector (thetaSubgroup (MonoidHom.id (SU n)) circleAngles (CG.pmul p q)) ρ) v = v ↔
        Matrix.mulVec C v = 0) := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    have key : ∀ b : Fin 4, CG.letterAnti 0 b = false := by decide
    simp [CG.anti, key] at hpq
  have hq0 : q ≠ 0 := by
    rintro rfl
    have key : ∀ b : Fin 4, CG.letterAnti b 0 = false := by decide
    simp [CG.anti, key] at hpq
  have hr0 : CG.pmul p q ≠ 0 := by
    intro h
    have key : ∀ a b : Fin 4, CG.letterMul a b = 0 → a = b := by decide
    have hpq' : p = q := funext fun i => key _ _ (congrFun h i)
    subst hpq'
    have key2 : ∀ a : Fin 4, CG.letterAnti a a = false := by decide
    simp [CG.anti, key2] at hpq
  obtain ⟨hanti, -, hPP, hPHerm, k, hk⟩ := CG.pauli_anticomm p q
  obtain ⟨-, -, hQQ, hQHerm, -⟩ := CG.pauli_anticomm q p
  obtain ⟨-, -, -, hRHerm, -⟩ := CG.pauli_anticomm (CG.pmul p q) p
  have hPQ : pauli p * pauli q = -(pauli q * pauli p) := hanti hpq
  have hQP : pauli q * pauli p = -(pauli p * pauli q) := by rw [hPQ, neg_neg]
  have hPH : star (pauli p) = pauli p := hPHerm
  have hQH : star (pauli q) = pauli q := hQHerm
  have hRH : star (pauli (CG.pmul p q)) = pauli (CG.pmul p q) := hRHerm
  set P := pauli p with hPdef
  set Q := pauli q with hQdef
  set R := pauli (CG.pmul p q) with hRdef
  set K : Mat n := (-Complex.I) • (P * Q) with hKdef
  have hKK : K * K = 1 := by
    rw [hKdef, smul_mul_smul_comm]
    have : P * Q * (P * Q) = -1 := by
      calc P * Q * (P * Q) = P * (Q * P) * Q := by noncomm_ring
        _ = -1 := by rw [hQP, mul_neg, neg_mul, ← mul_assoc, hPP, one_mul, hQQ]
    rw [this, smul_neg, neg_mul_neg, Complex.I_mul_I, neg_one_smul, neg_neg]
  have hKH : star K = K := by
    rw [hKdef, star_smul, star_mul, hPH, hQH, hQP]
    simp [smul_neg, neg_smul, Complex.conj_I]
  have hPK : P * K = (-Complex.I) • Q := by
    rw [hKdef, mul_smul_comm, ← mul_assoc, hPP, one_mul]
  have hKP : K * P = -(P * K) := by
    rw [hPK, hKdef, smul_mul_assoc, mul_assoc, hQP, mul_neg, ← mul_assoc, hPP, one_mul, smul_neg]
  let xP : PL n := ⟨P, Q, hPP, hPH, hQQ, hPQ⟩
  let xQ : PL n := ⟨Q, P, hQQ, hQH, hPP, hQP⟩
  let xK : PL n := ⟨K, P, hKK, hKH, hPP, hKP⟩
  let g : SU n := rotSU xP (-(Real.pi / 4)) * rotSU xQ (-(Real.pi / 4))
  have hgmat : (g : Mat n) = (Real.sqrt 2 / 2 * (Real.sqrt 2 / 2)) •
      ((1 - Complex.I • P) * (1 - Complex.I • Q)) := by
    show rotR P _ * rotR Q _ = _
    rw [rot_quarter, rot_quarter, smul_mul_smul_comm]
  have ha := Z_sq P hPP
  have hb := Z_sq Q hQQ
  have hba : (Complex.I • Q) * (Complex.I • P) = -((Complex.I • P) * (Complex.I • Q)) := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, hQP, smul_neg]
  obtain ⟨W1, W2, W3⟩ := quat_rels _ _ ha hb hba
  have hab : -((Complex.I • P) * (Complex.I • Q)) = Complex.I • K := by
    rw [hKdef, smul_mul_smul_comm, smul_smul, Complex.I_mul_I]; simp
  rw [hab] at W2 W3
  have hgP : (g : Mat n) * P = Q * (g : Mat n) := by
    have := conj_scale _ _ _ (Real.sqrt 2 / 2 * (Real.sqrt 2 / 2)) (-Complex.I) W1
    rw [negI_I, negI_I] at this; rw [hgmat]; exact this
  have hgQ : (g : Mat n) * Q = K * (g : Mat n) := by
    have := conj_scale _ _ _ (Real.sqrt 2 / 2 * (Real.sqrt 2 / 2)) (-Complex.I) W2
    rw [negI_I, negI_I] at this; rw [hgmat]; exact this
  have hgK : (g : Mat n) * K = P * (g : Mat n) := by
    have := conj_scale _ _ _ (Real.sqrt 2 / 2 * (Real.sqrt 2 / 2)) (-Complex.I) W3
    rw [negI_I, negI_I] at this; rw [hgmat]; exact this
  set U : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ := (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) with hUdef
  have C1 : gen ρ xQ = U * gen ρ xP * star U := gen_conj' ρ xP xQ g hgP
  have C2 : gen ρ xK = U * gen ρ xQ * star U := gen_conj' ρ xQ xK g hgQ
  have C3 : gen ρ xP = U * gen ρ xK * star U := gen_conj' ρ xK xP g hgK
  have hUs : star U * U = 1 := unit_star_mul ρ g
  have hSdef : ∀ s : ℝ, Real.cos (2 * s) • Q + (-Real.sin (2 * s)) • K = Q * rotR P (-(2 * s)) := by
    intro s
    unfold rotR; rw [Real.cos_neg, Real.sin_neg, hKdef]
    simp only [mul_add, mul_smul_comm, mul_one, hQP, smul_neg, neg_smul, neg_neg, mul_neg]
  have ysq : ∀ s : ℝ, (Real.cos (2 * s) • Q + (-Real.sin (2 * s)) • K) *
      (Real.cos (2 * s) • Q + (-Real.sin (2 * s)) • K) = 1 := by
    intro s
    rw [hSdef]
    calc Q * rotR P (-(2 * s)) * (Q * rotR P (-(2 * s)))
        = Q * (rotR P (-(2 * s)) * Q) * rotR P (-(2 * s)) := by noncomm_ring
      _ = 1 := by
        rw [intertwine_anti P Q hPQ, ← mul_assoc, hQQ, one_mul, rotR_add P hPP, neg_neg, add_neg_cancel,
          rotR_zero]
  have yherm : ∀ s : ℝ, star (Real.cos (2 * s) • Q + (-Real.sin (2 * s)) • K) =
      Real.cos (2 * s) • Q + (-Real.sin (2 * s)) • K := by
    intro s
    simp only [star_add, star_smul, star_trivial, hQH, hKH]
  have yanti : ∀ s : ℝ, (Real.cos (2 * s) • Q + (-Real.sin (2 * s)) • K) * P =
      -(P * (Real.cos (2 * s) • Q + (-Real.sin (2 * s)) • K)) := by
    intro s
    calc (Real.cos (2 * s) • Q + (-Real.sin (2 * s)) • K) * P
        = Real.cos (2 * s) • (Q * P) + (-Real.sin (2 * s)) • (K * P) := by
          rw [add_mul, smul_mul_assoc, smul_mul_assoc]
      _ = -(Real.cos (2 * s) • (P * Q) + (-Real.sin (2 * s)) • (P * K)) := by
          rw [hQP, hKP, smul_neg, smul_neg, neg_add]
      _ = _ := by rw [mul_add, mul_smul_comm (Real.cos (2 * s)) P Q, mul_smul_comm (-Real.sin (2 * s)) P K]
  let y : ℝ → PL n := fun s => ⟨Real.cos (2 * s) • Q + (-Real.sin (2 * s)) • K, P, ysq s, yherm s, hPP, yanti s⟩
  have hc : ∀ s : ℝ, (rotSU xP s : Mat n) * Q = (y s).S * (rotSU xP s : Mat n) := by
    intro s
    show rotR P s * Q = (Real.cos (2 * s) • Q + (-Real.sin (2 * s)) • K) * rotR P s
    rw [hSdef, intertwine_anti P Q hPQ, mul_assoc, rotR_add P hPP]
    congr 2; ring
  have hL : ∀ s, gen ρ (y s) = Real.cos (2 * s) • gen ρ xQ + (-Real.sin (2 * s)) • gen ρ xK :=
    fun s => gen_lin ρ xQ xK (y s) _ _ rfl
  have hCj : ∀ s, gen ρ (y s) = phi ρ xP s * gen ρ xQ * star (phi ρ xP s) :=
    fun s => gen_conj' ρ xQ (y s) (rotSU xP s) (hc s)
  set XP := gen ρ xP with hXP
  set XQ := gen ρ xQ with hXQ
  set XK := gen ρ xK with hXK
  have hfun : (fun s : ℝ => exp (s • XP) * XQ * exp (s • -XP)) =
      fun s => Real.cos (2 * s) • XQ + (-Real.sin (2 * s)) • XK := by
    funext s
    rw [← hL s, hCj s, star_phi, gen_spec, gen_spec, neg_smul, smul_neg]
  have d1 := deriv_conj XP XQ
  rw [hfun] at d1
  have d2 : HasDerivAt (fun s : ℝ => Real.cos (2 * s) • XQ + (-Real.sin (2 * s)) • XK)
      ((-Real.sin (2 * 0) * (2 * 1)) • XQ + (-(Real.cos (2 * 0) * (2 * 1))) • XK) 0 :=
    (((hasDerivAt_id' (0:ℝ)).const_mul 2).cos.smul_const XQ).add
      (((hasDerivAt_id' (0:ℝ)).const_mul 2).sin.neg.smul_const XK)
  have R1 : XP * XQ - XQ * XP = (-2 : ℂ) • XK := by
    rw [d1.unique d2]
    simp only [mul_zero, Real.sin_zero, Real.cos_zero, neg_zero, zero_mul, zero_smul, zero_add, one_mul, mul_one]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    norm_num
  have R2 : XQ * XK - XK * XQ = (-2 : ℂ) • XP := by
    have := comm_conj U XP XQ hUs
    rw [← C1, ← C2, R1, mul_smul_comm, smul_mul_assoc, ← C3] at this
    exact this.symm
  have R3 : XK * XP - XP * XK = (-2 : ℂ) • XQ := by
    have := comm_conj U XQ XK hUs
    rw [← C2, ← C3, R2, mul_smul_comm, smul_mul_assoc, ← C1] at this
    exact this.symm
  have herm : ∀ X : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ, star X = -X → ((-Complex.I) • X).IsHermitian := by
    intro X hX
    unfold Matrix.IsHermitian
    rw [← Matrix.star_eq_conjTranspose, star_smul, hX]
    simp [Complex.conj_I]
  have comm : ∀ X Y Z : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ, X * Y - Y * X = (-2 : ℂ) • Z →
      ((-Complex.I) • X) * ((-Complex.I) • Y) - ((-Complex.I) • Y) * ((-Complex.I) • X) =
        (2 * Complex.I) • ((-Complex.I) • Z) := by
    intro X Y Z h
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, h, smul_smul, smul_smul]
    congr 1; ring
  have conj : ∀ X : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ, U * ((-Complex.I) • X) * star U = (-Complex.I) • (U * X * star U) := by
    intro X; rw [mul_smul_comm, smul_mul_assoc]
  have fixed_gen : ∀ (x : PL n) (r : Fin n → Fin 4) (hr0 : r ≠ 0)
      (hrot : ∀ θ, ∃ θ', ConstGapCircuits.rotation r θ = rotR x.S θ')
      (hrot' : ∀ θ', ∃ θ, rotR x.S θ' = ConstGapCircuits.rotation r θ) (v : Fin ρ.dim → ℂ),
      Matrix.mulVec (subgroupProjector (thetaSubgroup (MonoidHom.id (SU n)) circleAngles r) ρ) v = v ↔
        Matrix.mulVec ((-Complex.I) • gen ρ x) v = 0 := by
    intro x r hr0 hrot hrot' v
    rw [(CG.subgroupProjector_spec _ ρ).2.2.2 v, CG.circleTheta_fixed n hn ⟨r, hr0⟩ ρ v]
    rw [Matrix.smul_mulVec, smul_eq_zero, or_iff_right (by simp [Complex.I_ne_zero]), ← fixed_vec]
    simp_rw [← gen_spec]
    constructor
    · intro h t
      obtain ⟨θ, hθ⟩ := hrot' t
      exact h (rotSU x t) ⟨θ, hθ⟩
    · rintro h W ⟨θ, hθ⟩
      obtain ⟨θ', hθ'⟩ := hrot θ
      have : W = rotSU x θ' := Subtype.ext (hθ.trans hθ')
      subst this
      exact h θ'
  have hKR : K = ((-Complex.I) * Complex.I ^ (k : ℕ)) • R := by rw [hKdef, hk, smul_smul]
  have hRK : R = K ∨ R = -K := by
    have contra : ∀ μ : ℂ, star μ = -μ → K = μ • R → False := by
      intro μ hμ hK
      have h1 : K = -K := by
        conv_lhs => rw [← hKH]
        rw [hK, star_smul, hμ, hRH, neg_smul]
      apply one_ne_neg_one_mat (n := n)
      calc (1 : Mat n) = K * K := hKK.symm
        _ = K * (-K) := by rw [← h1]
        _ = -1 := by rw [mul_neg, hKK]
    fin_cases k
    · exact (contra (-Complex.I) (by simp [Complex.conj_I]) (by simpa using hKR)).elim
    · left; simpa using hKR.symm
    · exact (contra Complex.I (by simp [Complex.conj_I]) (by simpa [pow_two] using hKR)).elim
    · right; rw [hKR]; simp [pow_succ, Complex.I_mul_I]
  have rotP : ∀ θ, ∃ θ', ConstGapCircuits.rotation p θ = rotR xP.S θ' := fun θ => ⟨θ, rotation_eq p θ⟩
  have rotP' : ∀ θ', ∃ θ, rotR xP.S θ' = ConstGapCircuits.rotation p θ := fun θ => ⟨θ, (rotation_eq p θ).symm⟩
  have rotQ : ∀ θ, ∃ θ', ConstGapCircuits.rotation q θ = rotR xQ.S θ' := fun θ => ⟨θ, rotation_eq q θ⟩
  have rotQ' : ∀ θ', ∃ θ, rotR xQ.S θ' = ConstGapCircuits.rotation q θ := fun θ => ⟨θ, (rotation_eq q θ).symm⟩
  have rotK : ∀ θ, ∃ θ', ConstGapCircuits.rotation (CG.pmul p q) θ = rotR xK.S θ' := by
    intro θ
    rcases hRK with h | h
    · exact ⟨θ, by rw [rotation_eq, ← hRdef, h]⟩
    · exact ⟨-θ, by rw [rotation_eq, ← hRdef, h, rotR_neg]⟩
  have rotK' : ∀ θ', ∃ θ, rotR xK.S θ' = ConstGapCircuits.rotation (CG.pmul p q) θ := by
    intro θ
    rcases hRK with h | h
    · exact ⟨θ, by rw [rotation_eq, ← hRdef, h]⟩
    · exact ⟨-θ, by rw [rotation_eq, ← hRdef, h, rotR_neg, neg_neg]⟩
  refine ⟨(-Complex.I) • XP, (-Complex.I) • XQ, (-Complex.I) • XK, U, herm XP (gen_skew ρ xP),
    herm XQ (gen_skew ρ xQ), herm XK (gen_skew ρ xK), comm _ _ _ R1, comm _ _ _ R2, comm _ _ _ R3,
    (ρ.hom g).2, ?_, ?_, ?_, fixed_gen xP p hp0 rotP rotP', fixed_gen xQ q hq0 rotQ rotQ',
    fixed_gen xK (CG.pmul p q) hr0 rotK rotK'⟩
  · rw [conj, ← C1]
  · rw [conj, ← C2]
  · rw [conj, ← C3]

