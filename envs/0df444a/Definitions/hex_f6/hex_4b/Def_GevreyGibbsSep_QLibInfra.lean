-- Prove2me | Definitions.hex_f6.hex_4b.Def_GevreyGibbsSep_QLibInfra
-- name    : GevreyGibbsSep_QLibInfra
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T13:15:34.233319+00:00
-- url     : https://prove2.me/theorems/f64bff4b-995b-5342-90da-3d23c9fc75d1
-- title:
--   Quantum query-model infrastructure (relabelings, copies, query programs)
-- statement:
--   Infrastructure for first-order quantum query algorithms on the register $\ell^2(\mathbb R^d\times\mathbb R^d\times W)$.
--
--   1. Basis relabelings: for a bijection $e$ of index sets, the unitary $|z\rangle\mapsto|e(z)\rangle$. The gradient oracle $|x,b,w\rangle\mapsto|x,b+\nabla E(x),w\rangle$ is such a relabeling.
--   2. Fiberwise flag rotations on $\ell^2(X\times\{0,1\})$ with angle $\arcsin\sqrt{a(x)}$, and support subspaces with their orthogonal projections.
--   3. Copies: a register of $C$ independent copies, the lift of a single-copy unitary to copy $c$, product states $\bigotimes_c\varphi_c$, and the action of lifted unitaries on product states.
--   4. Query programs: an inductive predicate stating that an instance-dependent unitary is realized with $T$ oracle calls. It is closed under composition, inverse, iteration and lifting to a copy. Every realized unitary is the final state map of a `FirstOrderQAlg` with $T$ queries.
--   5. The output law of a product final state is the product of the copies' Born probabilities pushed through the classical post-processing.
--
--   This is the reusable model layer of the quantum upper bound in the separation theorem.
-- source:
--   arXiv:2608.24527, Provable Quantum-Classical Separation for Continuous Gibbs Sampling (STOC 2027 paper 68), Theorem 2 / Eq. (8): quantum upper bound via Grover-amplified rejection sampling; supporting library for the child theorem GevreyGibbsSep.quantum_upper_bound

import Mathlib
import Definitions.hex_ad.hex_0b.Def_GevreyGibbsSep_finalState
import Definitions.hex_9c.hex_1c.Def_GevreyGibbsSep_FirstOrderQAlg
import Definitions.hex_c4.hex_71.Def_GevreyGibbsSep_gradOracle
import Definitions.hex_db.hex_f9.Def_GevreyGibbsSep_QH
import Definitions.hex_18.hex_f9.Def_GevreyGibbsSep_qOutputLaw
import Definitions.hex_f9.hex_e0.Def_GevreyGibbsSep_QReg

section
open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace GevreyGibbsSep.QI

noncomputable abbrev L2 (X : Type) := lp (fun _ : X => ℂ) 2

theorem memℓp_comp {X Y : Type} (e : X ≃ Y) (ψ : L2 Y) :
    Memℓp (fun x => (ψ : Y → ℂ) (e x)) 2 := by
  have h := (lp.memℓp ψ)
  rw [memℓp_gen_iff (by norm_num)] at h ⊢
  exact (e.summable_iff (f := fun i => ‖(ψ : Y → ℂ) i‖ ^ (2 : ℝ≥0∞).toReal)).2 h

theorem norm_comp {X Y : Type} (e : X ≃ Y) (ψ : L2 Y) :
    ‖(⟨fun x => (ψ : Y → ℂ) (e x), memℓp_comp e ψ⟩ : L2 X)‖ = ‖ψ‖ := by
  have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
    (⟨fun x => (ψ : Y → ℂ) (e x), memℓp_comp e ψ⟩ : L2 X)
  have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ψ
  have h3 : ∑' i, ‖(ψ : Y → ℂ) (e i)‖ ^ (2 : ℝ≥0∞).toReal
      = ∑' i, ‖(ψ : Y → ℂ) i‖ ^ (2 : ℝ≥0∞).toReal :=
    e.tsum_eq (fun i => ‖(ψ : Y → ℂ) i‖ ^ (2 : ℝ≥0∞).toReal)
  have h4 : ‖(⟨fun x => (ψ : Y → ℂ) (e x), memℓp_comp e ψ⟩ : L2 X)‖ ^ (2 : ℝ≥0∞).toReal
      = ‖ψ‖ ^ (2 : ℝ≥0∞).toReal := by rw [h1, h2]; exact h3
  have hp : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [hp] at h4
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast h4)

noncomputable def relabel {X Y : Type} (e : X ≃ Y) : L2 X ≃ₗᵢ[ℂ] L2 Y :=
  { toFun := fun ψ => ⟨fun y => (ψ : X → ℂ) (e.symm y), memℓp_comp e.symm ψ⟩
    invFun := fun ψ => ⟨fun x => (ψ : Y → ℂ) (e x), memℓp_comp e ψ⟩
    map_add' := fun ψ φ => by ext z; rfl
    map_smul' := fun c ψ => by ext z; rfl
    left_inv := fun ψ => by ext z; simp
    right_inv := fun ψ => by ext z; simp
    norm_map' := fun ψ => norm_comp e.symm ψ }

@[simp] theorem relabel_apply {X Y : Type} (e : X ≃ Y) (ψ : L2 X) (y : Y) :
    (relabel e ψ : Y → ℂ) y = (ψ : X → ℂ) (e.symm y) := rfl

@[simp] theorem relabel_symm_apply {X Y : Type} (e : X ≃ Y) (ψ : L2 Y) (x : X) :
    ((relabel e).symm ψ : X → ℂ) x = (ψ : Y → ℂ) (e x) := rfl

theorem relabel_trans {X Y Z : Type} (e : X ≃ Y) (f : Y ≃ Z) :
    relabel (e.trans f) = (relabel e).trans (relabel f) := by
  ext ψ z; rfl

theorem relabel_symm {X Y : Type} (e : X ≃ Y) : relabel e.symm = (relabel e).symm := by
  ext ψ z; rfl

theorem relabel_refl {X : Type} : relabel (Equiv.refl X) = LinearIsometryEquiv.refl ℂ _ := by
  ext ψ z; rfl

open Classical in
noncomputable def ket {X : Type} (x : X) : L2 X := lp.single 2 x 1

open Classical in
theorem ket_apply {X : Type} (x y : X) : (ket x : X → ℂ) y = if y = x then 1 else 0 := by
  simp [ket, lp.single_apply, Pi.single_apply]

theorem relabel_ket {X Y : Type} (e : X ≃ Y) (x : X) : relabel e (ket x) = ket (e x) := by
  classical
  ext y
  rw [relabel_apply, ket_apply, ket_apply]
  simp only [Equiv.symm_apply_eq]

noncomputable def oracleEquiv {d : ℕ} (W : Type) (E : (Fin d → ℝ) → ℝ) : QReg d W ≃ QReg d W where
  toFun z := (z.1, z.2.1 + grad E z.1, z.2.2)
  invFun z := (z.1, z.2.1 - grad E z.1, z.2.2)
  left_inv z := by simp
  right_inv z := by simp

theorem gradOracle_eq {d : ℕ} {W : Type} (E : (Fin d → ℝ) → ℝ) :
    (gradOracle E : QH d W ≃ₗᵢ[ℂ] QH d W) = relabel (oracleEquiv W E) := by
  ext ψ z; rfl

end GevreyGibbsSep.QI

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace GevreyGibbsSep.QI

theorem summable_norm_sq {X : Type} (ψ : L2 X) : Summable (fun x => ‖(ψ : X → ℂ) x‖ ^ 2) := by
  have h := lp.memℓp ψ
  rw [memℓp_gen_iff (by norm_num)] at h
  simpa using h

theorem norm_sq_eq_tsum {X : Type} (ψ : L2 X) : ‖ψ‖ ^ 2 = ∑' x, ‖(ψ : X → ℂ) x‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ψ
  simpa using h

theorem hasSum_norm_sq {X : Type} (ψ : L2 X) : HasSum (fun x => ‖(ψ : X → ℂ) x‖ ^ 2) (‖ψ‖ ^ 2) := by
  rw [norm_sq_eq_tsum]; exact (summable_norm_sq ψ).hasSum

theorem memℓp_of_summable {X : Type} (f : X → ℂ) (h : Summable (fun x => ‖f x‖ ^ 2)) :
    Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num)]; simpa using h

def suppSub {X : Type} (P : X → Prop) : Submodule ℂ (L2 X) where
  carrier := {ψ | ∀ x, ¬ P x → (ψ : X → ℂ) x = 0}
  add_mem' := by
    intro a b ha hb x hx; simp [ha x hx, hb x hx]
  zero_mem' := by intro x _; simp
  smul_mem' := by
    intro c a ha x hx; simp [ha x hx]

theorem isClosed_suppSub {X : Type} (P : X → Prop) : IsClosed (suppSub P : Set (L2 X)) := by
  have : (suppSub P : Set (L2 X)) = ⋂ x ∈ {x | ¬ P x}, (fun ψ : L2 X => (ψ : X → ℂ) x) ⁻¹' {0} := by
    ext ψ; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]; rfl
  rw [this]
  refine isClosed_biInter fun x _ => ?_
  exact isClosed_singleton.preimage (lp.evalCLM ℂ (fun _ : X => ℂ) 2 x).continuous

instance suppSub_complete {X : Type} (P : X → Prop) : CompleteSpace (suppSub P) :=
  (isClosed_suppSub P).completeSpace_coe

instance suppSub_hasOrthogonalProjection {X : Type} (P : X → Prop) :
    (suppSub P).HasOrthogonalProjection := inferInstance

open Classical in

noncomputable def restrictP {X : Type} (P : X → Prop) (ψ : L2 X) : L2 X :=
  ⟨fun x => if P x then (ψ : X → ℂ) x else 0, by
    apply memℓp_of_summable
    refine (summable_norm_sq ψ).of_nonneg_of_le (fun _ => by positivity) (fun x => ?_)
    split_ifs <;> simp⟩

open Classical in
theorem restrictP_apply {X : Type} (P : X → Prop) (ψ : L2 X) (x : X) :
    (restrictP P ψ : X → ℂ) x = if P x then (ψ : X → ℂ) x else 0 := rfl

open Classical in
theorem starProjection_suppSub_apply {X : Type} (P : X → Prop) (ψ : L2 X) (x : X) :
    ((suppSub P).starProjection ψ : X → ℂ) x = if P x then (ψ : X → ℂ) x else 0 := by
  have hmem : restrictP P ψ ∈ suppSub P := by
    intro y hy; simp [restrictP_apply, hy]
  have key : (suppSub P).starProjection ψ = restrictP P ψ := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem
    intro w hw
    rw [lp.inner_eq_tsum]
    have : ∀ i, ⟪((ψ - restrictP P ψ : L2 X) : X → ℂ) i, (w : X → ℂ) i⟫_ℂ = 0 := by
      intro i
      simp only [lp.coeFn_sub, Pi.sub_apply, restrictP_apply]
      by_cases hi : P i
      · simp [hi]
      · simp [hi, hw i hi]
    rw [tsum_congr this, tsum_zero]
  rw [key, restrictP_apply]

end GevreyGibbsSep.QI

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace GevreyGibbsSep.QI

theorem ennsum_eq {X : Type} (ψ : L2 X) :
    ∑' x, ENNReal.ofReal (‖(ψ : X → ℂ) x‖ ^ 2) = ENNReal.ofReal (‖ψ‖ ^ 2) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (summable_norm_sq ψ),
    norm_sq_eq_tsum]

theorem summable_of_ennsum {X : Type} (f : X → ℂ)
    (h : ∑' x, ENNReal.ofReal (‖f x‖ ^ 2) ≠ ⊤) : Summable (fun x => ‖f x‖ ^ 2) := by
  have := ENNReal.summable_toReal h
  simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using this

theorem memℓp_of_ennsum {X : Type} (f : X → ℂ)
    (h : ∑' x, ENNReal.ofReal (‖f x‖ ^ 2) ≠ ⊤) : Memℓp f 2 :=
  memℓp_of_summable f (summable_of_ennsum f h)

theorem norm_eq_of_ennsum {X Y : Type} (φ : L2 X) (ψ : L2 Y)
    (h : ∑' x, ENNReal.ofReal (‖(φ : X → ℂ) x‖ ^ 2) = ∑' y, ENNReal.ofReal (‖(ψ : Y → ℂ) y‖ ^ 2)) :
    ‖φ‖ = ‖ψ‖ := by
  rw [ennsum_eq, ennsum_eq] at h
  have h2 := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).1 h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

theorem ennsum_ne_top {X : Type} (ψ : L2 X) :
    ∑' x, ENNReal.ofReal (‖(ψ : X → ℂ) x‖ ^ 2) ≠ ⊤ := by
  rw [ennsum_eq]; exact ENNReal.ofReal_ne_top

theorem rot_norm (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (u v : ℂ) :
    ‖(c : ℂ) * u - (s : ℂ) * v‖ ^ 2 + ‖(s : ℂ) * u + (c : ℂ) * v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq]
  rw [Complex.normSq_sub, Complex.normSq_add]
  simp only [Complex.normSq_mul, Complex.normSq_ofReal, map_mul, Complex.conj_ofReal,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
  have hu := Complex.normSq_apply u
  have hv := Complex.normSq_apply v
  simp only [Complex.conj_re, Complex.conj_im]
  nlinarith [hcs]

theorem rot_ennsum {X : Type} (f g : X × Bool → ℂ)
    (h : ∀ x, ‖f (x, false)‖ ^ 2 + ‖f (x, true)‖ ^ 2 = ‖g (x, false)‖ ^ 2 + ‖g (x, true)‖ ^ 2) :
    ∑' p, ENNReal.ofReal (‖f p‖ ^ 2) = ∑' p, ENNReal.ofReal (‖g p‖ ^ 2) := by
  have e1 := ENNReal.tsum_prod (f := fun x b => ENNReal.ofReal (‖f (x, b)‖ ^ 2))
  have e2 := ENNReal.tsum_prod (f := fun x b => ENNReal.ofReal (‖g (x, b)‖ ^ 2))
  simp only [Prod.mk.eta] at e1 e2
  rw [e1, e2]
  congr 1; funext x
  rw [tsum_fintype, tsum_fintype, Fintype.sum_bool, Fintype.sum_bool,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), add_comm (‖f (x, true)‖ ^ 2),
    add_comm (‖g (x, true)‖ ^ 2), h x]

noncomputable def rotFun {X : Type} (a : X → ℝ) (ψ : X × Bool → ℂ) : X × Bool → ℂ :=
  fun p => if p.2 then (Real.sqrt (a p.1) : ℂ) * ψ (p.1, false) + (Real.sqrt (1 - a p.1) : ℂ) * ψ (p.1, true)
    else (Real.sqrt (1 - a p.1) : ℂ) * ψ (p.1, false) - (Real.sqrt (a p.1) : ℂ) * ψ (p.1, true)

noncomputable def rotInvFun {X : Type} (a : X → ℝ) (ψ : X × Bool → ℂ) : X × Bool → ℂ :=
  fun p => if p.2 then (Real.sqrt (1 - a p.1) : ℂ) * ψ (p.1, true) - (Real.sqrt (a p.1) : ℂ) * ψ (p.1, false)
    else (Real.sqrt (1 - a p.1) : ℂ) * ψ (p.1, false) + (Real.sqrt (a p.1) : ℂ) * ψ (p.1, true)

theorem rot_fiber {X : Type} (a : X → ℝ) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) (ψ : X × Bool → ℂ) (x : X) :
    ‖rotFun a ψ (x, false)‖ ^ 2 + ‖rotFun a ψ (x, true)‖ ^ 2
      = ‖ψ (x, false)‖ ^ 2 + ‖ψ (x, true)‖ ^ 2 := by
  simp only [rotFun, if_true, Bool.false_eq_true, if_false]
  apply rot_norm
  rw [Real.sq_sqrt (by linarith [(ha x).2]), Real.sq_sqrt (ha x).1]; ring

theorem rotInv_fiber {X : Type} (a : X → ℝ) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) (ψ : X × Bool → ℂ) (x : X) :
    ‖rotInvFun a ψ (x, false)‖ ^ 2 + ‖rotInvFun a ψ (x, true)‖ ^ 2
      = ‖ψ (x, false)‖ ^ 2 + ‖ψ (x, true)‖ ^ 2 := by
  simp only [rotInvFun, if_true, Bool.false_eq_true, if_false]
  have := rot_norm (Real.sqrt (1 - a x)) (-Real.sqrt (a x)) (by
    rw [neg_sq, Real.sq_sqrt (by linarith [(ha x).2]), Real.sq_sqrt (ha x).1]; ring)
    (ψ (x, false)) (ψ (x, true))
  rw [← this]; push_cast; ring_nf

noncomputable def rotL2 {X : Type} (a : X → ℝ) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) (ψ : L2 (X × Bool)) :
    L2 (X × Bool) :=
  ⟨rotFun a ψ, memℓp_of_ennsum _ (by
    rw [rot_ennsum _ _ (rot_fiber a ha ψ)]; exact ennsum_ne_top ψ)⟩

noncomputable def rotInvL2 {X : Type} (a : X → ℝ) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) (ψ : L2 (X × Bool)) :
    L2 (X × Bool) :=
  ⟨rotInvFun a ψ, memℓp_of_ennsum _ (by
    rw [rot_ennsum _ _ (rotInv_fiber a ha ψ)]; exact ennsum_ne_top ψ)⟩

noncomputable def fiberRot {X : Type} (a : X → ℝ) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) :
    L2 (X × Bool) ≃ₗᵢ[ℂ] L2 (X × Bool) :=
  { toFun := rotL2 a ha
    invFun := rotInvL2 a ha
    map_add' := fun ψ φ => by
      ext p; simp only [rotL2, rotFun, lp.coeFn_add, Pi.add_apply]; split_ifs <;> ring
    map_smul' := fun c ψ => by
      ext p; simp only [rotL2, rotFun, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> ring
    left_inv := fun ψ => by
      ext ⟨x, b⟩
      have h1 : (Real.sqrt (1 - a x) : ℂ) ^ 2 + (Real.sqrt (a x) : ℂ) ^ 2 = 1 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith [(ha x).2]),
          Real.sq_sqrt (ha x).1]; push_cast; ring
      cases b
      · simp only [rotL2, rotInvL2, rotFun, rotInvFun, Bool.false_eq_true, if_false, if_true]
        linear_combination (ψ : X × Bool → ℂ) (x, false) * h1
      · simp only [rotL2, rotInvL2, rotFun, rotInvFun, Bool.false_eq_true, if_false, if_true]
        linear_combination (ψ : X × Bool → ℂ) (x, true) * h1
    right_inv := fun ψ => by
      ext ⟨x, b⟩
      have h1 : (Real.sqrt (1 - a x) : ℂ) ^ 2 + (Real.sqrt (a x) : ℂ) ^ 2 = 1 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith [(ha x).2]),
          Real.sq_sqrt (ha x).1]; push_cast; ring
      cases b
      · simp only [rotL2, rotInvL2, rotFun, rotInvFun, Bool.false_eq_true, if_false, if_true]
        linear_combination (ψ : X × Bool → ℂ) (x, false) * h1
      · simp only [rotL2, rotInvL2, rotFun, rotInvFun, Bool.false_eq_true, if_false, if_true]
        linear_combination (ψ : X × Bool → ℂ) (x, true) * h1
    norm_map' := fun ψ => norm_eq_of_ennsum _ _ (rot_ennsum _ _ (rot_fiber a ha ψ)) }

theorem fiberRot_apply_false {X : Type} (a : X → ℝ) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) (ψ : L2 (X × Bool))
    (x : X) : (fiberRot a ha ψ : X × Bool → ℂ) (x, false) =
      (Real.sqrt (1 - a x) : ℂ) * (ψ : X × Bool → ℂ) (x, false)
        - (Real.sqrt (a x) : ℂ) * (ψ : X × Bool → ℂ) (x, true) := rfl

theorem fiberRot_apply_true {X : Type} (a : X → ℝ) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) (ψ : L2 (X × Bool))
    (x : X) : (fiberRot a ha ψ : X × Bool → ℂ) (x, true) =
      (Real.sqrt (a x) : ℂ) * (ψ : X × Bool → ℂ) (x, false)
        + (Real.sqrt (1 - a x) : ℂ) * (ψ : X × Bool → ℂ) (x, true) := rfl

end GevreyGibbsSep.QI

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace GevreyGibbsSep.QI

theorem slice_ennsum_le {K L : Type} (ψ : L2 (K × L)) (l : L) :
    ∑' k, ENNReal.ofReal (‖(ψ : K × L → ℂ) (k, l)‖ ^ 2) ≤
      ∑' p, ENNReal.ofReal (‖(ψ : K × L → ℂ) p‖ ^ 2) := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  exact ENNReal.le_tsum (f := fun l => ∑' k, ENNReal.ofReal (‖(ψ : K × L → ℂ) (k, l)‖ ^ 2)) l

noncomputable def slice {K L : Type} (ψ : L2 (K × L)) (l : L) : L2 K :=
  ⟨fun k => (ψ : K × L → ℂ) (k, l), memℓp_of_ennsum _ (ne_top_of_le_ne_top (ennsum_ne_top ψ)
    (slice_ennsum_le ψ l))⟩

@[simp] theorem slice_apply {K L : Type} (ψ : L2 (K × L)) (l : L) (k : K) :
    (slice ψ l : K → ℂ) k = (ψ : K × L → ℂ) (k, l) := rfl

theorem ennsum_prod_eq {K L : Type} (ψ : L2 (K × L)) :
    ∑' p, ENNReal.ofReal (‖(ψ : K × L → ℂ) p‖ ^ 2) =
      ∑' l, ENNReal.ofReal (‖slice ψ l‖ ^ 2) := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  congr 1; funext l
  rw [← ennsum_eq]; rfl

theorem tensor_ennsum {K L : Type} (U : L2 K ≃ₗᵢ[ℂ] L2 K) (ψ : L2 (K × L)) :
    ∑' p : K × L, ENNReal.ofReal (‖(U (slice ψ p.2) : K → ℂ) p.1‖ ^ 2) =
      ∑' p, ENNReal.ofReal (‖(ψ : K × L → ℂ) p‖ ^ 2) := by
  rw [ennsum_prod_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
  congr 1; funext l
  change ∑' a, ENNReal.ofReal (‖(U (slice ψ l) : K → ℂ) a‖ ^ 2) = _
  rw [ennsum_eq, LinearIsometryEquiv.norm_map]

noncomputable def tensorFun {K L : Type} (U : L2 K ≃ₗᵢ[ℂ] L2 K) (ψ : L2 (K × L)) : L2 (K × L) :=
  ⟨fun p => (U (slice ψ p.2) : K → ℂ) p.1, memℓp_of_ennsum _ (by
    rw [tensor_ennsum]; exact ennsum_ne_top ψ)⟩

theorem tensorFun_apply {K L : Type} (U : L2 K ≃ₗᵢ[ℂ] L2 K) (ψ : L2 (K × L)) (k : K) (l : L) :
    (tensorFun U ψ : K × L → ℂ) (k, l) = (U (slice ψ l) : K → ℂ) k := rfl

theorem slice_tensorFun {K L : Type} (U : L2 K ≃ₗᵢ[ℂ] L2 K) (ψ : L2 (K × L)) (l : L) :
    slice (tensorFun U ψ) l = U (slice ψ l) := by
  ext k; rfl

theorem slice_add {K L : Type} (ψ φ : L2 (K × L)) (l : L) :
    slice (ψ + φ) l = slice ψ l + slice φ l := by ext k; rfl

theorem slice_smul {K L : Type} (c : ℂ) (ψ : L2 (K × L)) (l : L) :
    slice (c • ψ) l = c • slice ψ l := by ext k; rfl

noncomputable def tensorId {K L : Type} (U : L2 K ≃ₗᵢ[ℂ] L2 K) : L2 (K × L) ≃ₗᵢ[ℂ] L2 (K × L) :=
  { toFun := tensorFun U
    invFun := tensorFun U.symm
    map_add' := fun ψ φ => by
      ext ⟨k, l⟩; simp only [tensorFun_apply, slice_add, map_add, lp.coeFn_add, Pi.add_apply]
    map_smul' := fun c ψ => by
      ext ⟨k, l⟩
      simp only [tensorFun_apply, slice_smul, map_smul, lp.coeFn_smul, Pi.smul_apply,
        RingHom.id_apply]
    left_inv := fun ψ => by
      ext ⟨k, l⟩; rw [tensorFun_apply, slice_tensorFun]; simp
    right_inv := fun ψ => by
      ext ⟨k, l⟩; rw [tensorFun_apply, slice_tensorFun]; simp
    norm_map' := fun ψ => norm_eq_of_ennsum _ _ (tensor_ennsum U ψ) }

theorem tensorId_apply {K L : Type} (U : L2 K ≃ₗᵢ[ℂ] L2 K) (ψ : L2 (K × L)) (k : K) (l : L) :
    (tensorId (L := L) U ψ : K × L → ℂ) (k, l) = (U (slice ψ l) : K → ℂ) k := rfl

theorem tensorId_trans {K L : Type} (U V : L2 K ≃ₗᵢ[ℂ] L2 K) :
    tensorId (L := L) (U.trans V) = (tensorId U).trans (tensorId V) := by
  ext ψ ⟨k, l⟩
  simp only [LinearIsometryEquiv.trans_apply]
  rw [tensorId_apply, tensorId_apply]
  change _ = (V (slice (tensorFun U ψ) l) : K → ℂ) k
  rw [slice_tensorFun]; rfl

theorem tensorId_symm {K L : Type} (U : L2 K ≃ₗᵢ[ℂ] L2 K) :
    tensorId (L := L) U.symm = (tensorId U).symm := by
  ext ψ p; rfl

theorem tensorId_relabel {K L : Type} (e : K ≃ K) :
    tensorId (L := L) (relabel e) = relabel (e.prodCongr (Equiv.refl L)) := by
  ext ψ ⟨k, l⟩; rfl

def splitEquiv (d : ℕ) (W₁ : Type) (C : ℕ) (c : Fin C) :
    QReg d (Fin C → QReg d W₁) ≃
      QReg d W₁ × ((Fin d → ℝ) × (Fin d → ℝ) × ({j : Fin C // j ≠ c} → QReg d W₁)) where
  toFun z := (z.2.2 c, (z.1, z.2.1, fun j => z.2.2 j.1))
  invFun p := (p.2.1, p.2.2.1, fun i => if h : i = c then p.1 else p.2.2.2 ⟨i, h⟩)
  left_inv z := by
    rcases z with ⟨x, b, w⟩
    simp only [Prod.mk.injEq, true_and]
    funext i; by_cases h : i = c
    · subst h; simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨q, x, b, r⟩
    simp only [dite_true, Prod.mk.injEq, true_and]
    funext j; simp [j.2]

noncomputable def liftC {d : ℕ} {W₁ : Type} {C : ℕ} (c : Fin C) (U : QH d W₁ ≃ₗᵢ[ℂ] QH d W₁) :
    QH d (Fin C → QReg d W₁) ≃ₗᵢ[ℂ] QH d (Fin C → QReg d W₁) :=
  (relabel (splitEquiv d W₁ C c)).trans ((tensorId U).trans (relabel (splitEquiv d W₁ C c)).symm)

theorem liftC_trans {d : ℕ} {W₁ : Type} {C : ℕ} (c : Fin C) (U V : QH d W₁ ≃ₗᵢ[ℂ] QH d W₁) :
    liftC c (U.trans V) = (liftC c U).trans (liftC c V) := by
  ext ψ z
  simp only [liftC, tensorId_trans, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]

theorem liftC_symm {d : ℕ} {W₁ : Type} {C : ℕ} (c : Fin C) (U : QH d W₁ ≃ₗᵢ[ℂ] QH d W₁) :
    liftC c U.symm = (liftC c U).symm := by
  ext ψ z
  simp only [liftC, tensorId_symm]
  rfl

theorem liftC_relabel {d : ℕ} {W₁ : Type} {C : ℕ} (c : Fin C) (e : QReg d W₁ ≃ QReg d W₁) :
    liftC c (relabel e) = relabel ((splitEquiv d W₁ C c).trans
      ((e.prodCongr (Equiv.refl _)).trans (splitEquiv d W₁ C c).symm)) := by
  rw [liftC, tensorId_relabel, ← relabel_symm, ← relabel_trans, ← relabel_trans]

theorem ennsum_pi_prod {Q : Type} : ∀ (C : ℕ) (f : Fin C → Q → ℝ≥0∞),
    ∑' w : Fin C → Q, ∏ c, f c (w c) = ∏ c, ∑' q, f c q
  | 0, f => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [tsum_fintype]; simp
  | C + 1, f => by
    rw [← (Fin.consEquiv (fun _ : Fin (C + 1) => Q)).tsum_eq]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod']
    simp only [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, ennsum_pi_prod C (fun c => f c.succ)]

open Classical in
noncomputable def prodAllFun {d : ℕ} {W₁ : Type} {C : ℕ} (φ : Fin C → QH d W₁) :
    QReg d (Fin C → QReg d W₁) → ℂ :=
  fun z => (if z.1 = 0 ∧ z.2.1 = 0 then 1 else 0) * ∏ c, (φ c : QReg d W₁ → ℂ) (z.2.2 c)

open Classical in
theorem prodAll_ennsum {d : ℕ} {W₁ : Type} {C : ℕ} (φ : Fin C → QH d W₁) :
    ∑' z, ENNReal.ofReal (‖prodAllFun φ z‖ ^ 2) = ∏ c, ENNReal.ofReal (‖φ c‖ ^ 2) := by
  have hz : ∀ z : QReg d (Fin C → QReg d W₁), ENNReal.ofReal (‖prodAllFun φ z‖ ^ 2) =
      (if z.1 = 0 then 1 else 0) * ((if z.2.1 = 0 then 1 else 0) *
        ∏ c, ENNReal.ofReal (‖(φ c : QReg d W₁ → ℂ) (z.2.2 c)‖ ^ 2)) := by
    rintro ⟨x, b, w⟩
    by_cases h1 : x = 0
    · by_cases h2 : b = 0
      · subst h1; subst h2
        simp only [prodAllFun, and_self, if_true, one_mul, norm_prod]
        rw [← Finset.prod_pow, ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)]
      · simp [prodAllFun, h2]
    · simp [prodAllFun, h1]
  have hpi := ennsum_pi_prod C (fun c q => ENNReal.ofReal (‖(φ c : QReg d W₁ → ℂ) q‖ ^ 2))
  beta_reduce at hpi
  rw [tsum_congr hz, ENNReal.tsum_prod', tsum_eq_single (0 : Fin d → ℝ) (fun x hx => by simp [hx]),
    ENNReal.tsum_prod', tsum_eq_single (0 : Fin d → ℝ) (fun x hx => by simp [hx])]
  simp only [if_true, one_mul]
  rw [hpi]
  exact Finset.prod_congr rfl (fun c _ => ennsum_eq (φ c))

noncomputable def prodAll {d : ℕ} {W₁ : Type} {C : ℕ} (φ : Fin C → QH d W₁) :
    QH d (Fin C → QReg d W₁) :=
  ⟨prodAllFun φ, memℓp_of_ennsum _ (by
    rw [prodAll_ennsum]
    exact ENNReal.prod_ne_top (fun c _ => ENNReal.ofReal_ne_top))⟩

open Classical in
theorem prodAll_apply {d : ℕ} {W₁ : Type} {C : ℕ} (φ : Fin C → QH d W₁)
    (z : QReg d (Fin C → QReg d W₁)) :
    (prodAll φ : QReg d (Fin C → QReg d W₁) → ℂ) z =
      (if z.1 = 0 ∧ z.2.1 = 0 then 1 else 0) * ∏ c, (φ c : QReg d W₁ → ℂ) (z.2.2 c) := rfl

theorem norm_prodAll {d : ℕ} {W₁ : Type} {C : ℕ} (φ : Fin C → QH d W₁) (hφ : ∀ c, ‖φ c‖ = 1) :
    ‖prodAll φ‖ = 1 := by
  have h := ennsum_eq (prodAll φ)
  change ∑' z, ENNReal.ofReal (‖prodAllFun φ z‖ ^ 2) = _ at h
  rw [prodAll_ennsum] at h
  simp only [hφ, one_pow, ENNReal.ofReal_one, Finset.prod_const_one] at h
  have h2 : ‖prodAll φ‖ ^ 2 = 1 := ENNReal.ofReal_eq_one.1 h.symm
  nlinarith [norm_nonneg (prodAll φ)]

theorem liftC_prodAll {d : ℕ} {W₁ : Type} {C : ℕ} (c : Fin C) (U : QH d W₁ ≃ₗᵢ[ℂ] QH d W₁)
    (φ : Fin C → QH d W₁) :
    liftC c U (prodAll φ) = prodAll (Function.update φ c (U (φ c))) := by
  classical

  set R : ((Fin d → ℝ) × (Fin d → ℝ) × ({j : Fin C // j ≠ c} → QReg d W₁)) → ℂ :=
    fun r => (if r.1 = 0 ∧ r.2.1 = 0 then 1 else 0) * ∏ j : {j : Fin C // j ≠ c}, (φ j : QReg d W₁ → ℂ) (r.2.2 j)
    with hR
  have hslice : ∀ r, slice (relabel (splitEquiv d W₁ C c) (prodAll φ)) r = R r • φ c := by
    intro r; ext q
    rw [slice_apply, relabel_apply, prodAll_apply]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hR]
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ c]
    simp only [splitEquiv, Equiv.coe_fn_symm_mk, dite_true]
    have : ∀ j : {j : Fin C // j ≠ c},
        (φ j.1 : QReg d W₁ → ℂ) (if h : j.1 = c then q else r.2.2 ⟨j.1, h⟩) =
          (φ j.1 : QReg d W₁ → ℂ) (r.2.2 j) := by
      intro j; simp [j.2]
    simp only [this]; ring
  ext z
  simp only [liftC, LinearIsometryEquiv.trans_apply]
  rw [relabel_symm_apply, tensorId_apply, hslice, map_smul, prodAll_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hR, splitEquiv, Equiv.coe_fn_mk]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ c]
  simp only [Function.update_self]
  have : ∀ j : {j : Fin C // j ≠ c},
      (Function.update φ c (U (φ c)) j.1 : QReg d W₁ → ℂ) (z.2.2 j.1) =
        (φ j.1 : QReg d W₁ → ℂ) (z.2.2 j.1) := by
    intro j; rw [Function.update_of_ne j.2]
  simp only [this]; ring

end GevreyGibbsSep.QI

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace GevreyGibbsSep.QI

noncomputable def ltpow {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) : ℕ → (H ≃ₗᵢ[ℂ] H)
  | 0 => LinearIsometryEquiv.refl ℂ H
  | j + 1 => (ltpow U j).trans U

inductive Realizes {d : ℕ} {W : Type} :
    ℕ → (((Fin d → ℝ) → ℝ) → (QH d W ≃ₗᵢ[ℂ] QH d W)) → Prop
  | const (U : QH d W ≃ₗᵢ[ℂ] QH d W) : Realizes 0 (fun _ => U)
  | oracle : Realizes 1 (fun E => gradOracle E)
  | oracleInv : Realizes 1 (fun E => (gradOracle E).symm)
  | comp {n m : ℕ} {F G : ((Fin d → ℝ) → ℝ) → (QH d W ≃ₗᵢ[ℂ] QH d W)} :
      Realizes n F → Realizes m G → Realizes (n + m) (fun E => (F E).trans (G E))

namespace Realizes

variable {d : ℕ} {W : Type}

theorem congr {n m : ℕ} {F G : ((Fin d → ℝ) → ℝ) → (QH d W ≃ₗᵢ[ℂ] QH d W)}
    (h : Realizes n F) (hn : n = m) (hFG : ∀ E, F E = G E) : Realizes m G := by
  subst hn
  have : F = G := funext hFG
  subst this; exact h

theorem symm {n : ℕ} {F : ((Fin d → ℝ) → ℝ) → (QH d W ≃ₗᵢ[ℂ] QH d W)}
    (h : Realizes n F) : Realizes n (fun E => (F E).symm) := by
  induction h with
  | const U => exact const U.symm
  | oracle => exact oracleInv
  | oracleInv => exact oracle.congr rfl (fun E => by ext ψ z; rfl)
  | comp _ _ ihF ihG =>
    exact (comp ihG ihF).congr (Nat.add_comm _ _) (fun E => by ext ψ z; rfl)

theorem iterate {n : ℕ} {F : ((Fin d → ℝ) → ℝ) → (QH d W ≃ₗᵢ[ℂ] QH d W)}
    (h : Realizes n F) : ∀ j : ℕ, Realizes (j * n) (fun E => ltpow (F E) j)
  | 0 => (const (LinearIsometryEquiv.refl ℂ _)).congr (by simp) (fun E => rfl)
  | j + 1 => (comp (iterate h j) h).congr (by rw [Nat.succ_mul]) (fun E => rfl)

noncomputable def runL (E : (Fin d → ℝ) → ℝ) (L : List (Bool × (QH d W ≃ₗᵢ[ℂ] QH d W)))
    (ψ : QH d W) : QH d W :=
  L.foldl (fun ψ s => if s.1 then (gradOracle E).symm (s.2 ψ) else gradOracle E (s.2 ψ)) ψ

theorem runL_nil (E : (Fin d → ℝ) → ℝ) (ψ : QH d W) : runL E [] ψ = ψ := rfl

theorem runL_cons (E : (Fin d → ℝ) → ℝ) (s : Bool × (QH d W ≃ₗᵢ[ℂ] QH d W))
    (L : List (Bool × (QH d W ≃ₗᵢ[ℂ] QH d W))) (ψ : QH d W) :
    runL E (s :: L) ψ =
      runL E L (if s.1 then (gradOracle E).symm (s.2 ψ) else gradOracle E (s.2 ψ)) := rfl

theorem runL_append (E : (Fin d → ℝ) → ℝ) (L M : List (Bool × (QH d W ≃ₗᵢ[ℂ] QH d W)))
    (ψ : QH d W) : runL E (L ++ M) ψ = runL E M (runL E L ψ) := by
  simp [runL, List.foldl_append]

def LNF (n : ℕ) (F : ((Fin d → ℝ) → ℝ) → (QH d W ≃ₗᵢ[ℂ] QH d W)) : Prop :=
  ∃ (L : List (Bool × (QH d W ≃ₗᵢ[ℂ] QH d W))) (V : QH d W ≃ₗᵢ[ℂ] QH d W),
    L.length = n ∧ ∀ E ψ, F E ψ = V (runL E L ψ)

theorem toLNF {n : ℕ} {F : ((Fin d → ℝ) → ℝ) → (QH d W ≃ₗᵢ[ℂ] QH d W)}
    (h : Realizes n F) : LNF n F := by
  induction h with
  | const U => exact ⟨[], U, rfl, fun E ψ => rfl⟩
  | oracle => exact ⟨[(false, LinearIsometryEquiv.refl ℂ _)], LinearIsometryEquiv.refl ℂ _, rfl,
      fun E ψ => rfl⟩
  | oracleInv => exact ⟨[(true, LinearIsometryEquiv.refl ℂ _)], LinearIsometryEquiv.refl ℂ _, rfl,
      fun E ψ => rfl⟩
  | comp _ _ ihF ihG =>
    obtain ⟨LF, VF, hLF, hF⟩ := ihF
    obtain ⟨LG, VG, hLG, hG⟩ := ihG
    rcases LG with _ | ⟨⟨b, U⟩, rest⟩
    · refine ⟨LF, VF.trans VG, by simp_all, fun E ψ => ?_⟩
      simp only [LinearIsometryEquiv.trans_apply, hF, hG, runL_nil]
    · refine ⟨LF ++ ((b, VF.trans U) :: rest), VG, by simp_all, fun E ψ => ?_⟩
      simp only [LinearIsometryEquiv.trans_apply, hF, hG, runL_append, runL_cons]

noncomputable def runFin {n : ℕ} (E : (Fin d → ℝ) → ℝ) (U : Fin (n + 1) → (QH d W ≃ₗᵢ[ℂ] QH d W))
    (inv : Fin n → Bool) (ψ : QH d W) : QH d W :=
  (List.finRange n).foldl
    (fun ψ i => U i.succ (if inv i then (gradOracle E).symm ψ else gradOracle E ψ)) (U 0 ψ)

theorem runFin_cons {n : ℕ} (E : (Fin d → ℝ) → ℝ) (W0 : QH d W ≃ₗᵢ[ℂ] QH d W)
    (U : Fin (n + 1) → (QH d W ≃ₗᵢ[ℂ] QH d W)) (b : Bool) (inv : Fin n → Bool) (ψ : QH d W) :
    runFin E (Fin.cons W0 U : Fin (n + 2) → _) (Fin.cons b inv : Fin (n + 1) → Bool) ψ =
      runFin E U inv (if b then (gradOracle E).symm (W0 ψ) else gradOracle E (W0 ψ)) := by
  unfold runFin
  rw [List.finRange_succ, List.foldl_cons, List.foldl_map]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem exists_runFin : ∀ (L : List (Bool × (QH d W ≃ₗᵢ[ℂ] QH d W))) (V : QH d W ≃ₗᵢ[ℂ] QH d W),
    ∃ (U : Fin (L.length + 1) → (QH d W ≃ₗᵢ[ℂ] QH d W)) (inv : Fin L.length → Bool),
      ∀ E ψ, runFin E U inv ψ = V (runL E L ψ)
  | [], V => ⟨fun _ => V, fun i => i.elim0, fun E ψ => rfl⟩
  | (b, W0) :: rest, V => by
    obtain ⟨U, inv, h⟩ := exists_runFin rest V
    refine ⟨Fin.cons W0 U, Fin.cons b inv, fun E ψ => ?_⟩
    rw [runFin_cons, h, runL_cons]

theorem toAlg {T : ℕ} {F : ((Fin d → ℝ) → ℝ) → (QH d W ≃ₗᵢ[ℂ] QH d W)}
    (h : Realizes T F) (start : QH d W) (hs : ‖start‖ = 1)
    (post : QReg d W → ProbabilityMeasure (Torus d)) :
    ∃ A : FirstOrderQAlg d W T, A.post = post ∧ ∀ E, finalState A E = F E start := by
  obtain ⟨L, V, hL, hF⟩ := h.toLNF
  subst hL
  obtain ⟨U, inv, hU⟩ := exists_runFin L V
  exact ⟨⟨start, hs, U, inv, post⟩, rfl, fun E => by rw [hF, ← hU]; rfl⟩

end Realizes

def swapFun (d : ℕ) (W₁ : Type) (C : ℕ) (c : Fin C) (z : QReg d (Fin C → QReg d W₁)) :
    QReg d (Fin C → QReg d W₁) :=
  ((z.2.2 c).1, (z.2.2 c).2.1, Function.update z.2.2 c (z.1, z.2.1, (z.2.2 c).2.2))

theorem swapFun_swapFun (d : ℕ) (W₁ : Type) (C : ℕ) (c : Fin C) (z : QReg d (Fin C → QReg d W₁)) :
    swapFun d W₁ C c (swapFun d W₁ C c z) = z := by
  rcases z with ⟨x, b, w⟩
  simp only [swapFun, Function.update_self, Function.update_idem, Prod.mk.injEq, true_and]
  funext i; by_cases h : i = c
  · subst h; simp
  · simp [h]

def swapEquiv (d : ℕ) (W₁ : Type) (C : ℕ) (c : Fin C) :
    QReg d (Fin C → QReg d W₁) ≃ QReg d (Fin C → QReg d W₁) where
  toFun := swapFun d W₁ C c
  invFun := swapFun d W₁ C c
  left_inv := swapFun_swapFun d W₁ C c
  right_inv := swapFun_swapFun d W₁ C c

theorem liftC_gradOracle {d : ℕ} {W₁ : Type} {C : ℕ} (c : Fin C) (E : (Fin d → ℝ) → ℝ) :
    liftC c (gradOracle E : QH d W₁ ≃ₗᵢ[ℂ] QH d W₁) =
      (relabel (swapEquiv d W₁ C c)).trans ((gradOracle E).trans (relabel (swapEquiv d W₁ C c))) := by
  rw [gradOracle_eq, gradOracle_eq, liftC_relabel, ← relabel_trans, ← relabel_trans]
  congr 1
  refine Equiv.ext (fun z => ?_)
  rcases z with ⟨x, b, w⟩
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, splitEquiv, swapEquiv,
    swapFun, oracleEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Function.update_self,
    Function.update_idem, Prod.map_apply, id_eq]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  by_cases h : i = c
  · subst h; simp
  · simp [h]

theorem Realizes.liftC {d : ℕ} {W₁ : Type} {C : ℕ} (c : Fin C) {n : ℕ}
    {F : ((Fin d → ℝ) → ℝ) → (QH d W₁ ≃ₗᵢ[ℂ] QH d W₁)} (h : Realizes n F) :
    Realizes (W := Fin C → QReg d W₁) n (fun E => QI.liftC c (F E)) := by
  have horc : Realizes (W := Fin C → QReg d W₁) 1
      (fun E => QI.liftC c (gradOracle E : QH d W₁ ≃ₗᵢ[ℂ] QH d W₁)) :=
    (Realizes.comp (Realizes.const _) (Realizes.comp Realizes.oracle (Realizes.const _))).congr
      rfl (fun E => (liftC_gradOracle c E).symm)
  induction h with
  | const U => exact Realizes.const _
  | oracle => exact horc
  | oracleInv => exact horc.symm.congr rfl (fun E => (liftC_symm c _).symm)
  | comp _ _ ihF ihG => exact (Realizes.comp ihF ihG).congr rfl (fun E => (liftC_trans c _ _).symm)

open Classical in
theorem ofReal_prodAll_sq {d : ℕ} {W₁ : Type} {C : ℕ} (φ : Fin C → QH d W₁)
    (z : QReg d (Fin C → QReg d W₁)) :
    ENNReal.ofReal (‖(prodAll φ : QReg d (Fin C → QReg d W₁) → ℂ) z‖ ^ 2) =
      (if z.1 = 0 then 1 else 0) * ((if z.2.1 = 0 then 1 else 0) *
        ∏ c, ENNReal.ofReal (‖(φ c : QReg d W₁ → ℂ) (z.2.2 c)‖ ^ 2)) := by
  rcases z with ⟨x, b, w⟩
  rw [prodAll_apply]
  by_cases h1 : x = 0
  · by_cases h2 : b = 0
    · subst h1; subst h2
      simp only [and_self, if_true, one_mul, norm_prod]
      rw [← Finset.prod_pow, ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)]
    · simp [h2]
  · simp [h1]

theorem qOutputLaw_prodAll {d : ℕ} {W₁ : Type} {C T : ℕ}
    (A : FirstOrderQAlg d (Fin C → QReg d W₁) T) (E : (Fin d → ℝ) → ℝ)
    (φ : Fin C → QH d W₁) (hφ : ∀ c, ‖φ c‖ = 1) (hfin : finalState A E = prodAll φ)
    (postW : (Fin C → QReg d W₁) → ProbabilityMeasure (Torus d))
    (hpost : ∀ z, A.post z = postW z.2.2) (S : Set (Torus d)) (hS : MeasurableSet S) :
    qOutputLaw A E S = ∑' w : Fin C → QReg d W₁,
      (∏ c, ENNReal.ofReal (‖(φ c : QReg d W₁ → ℂ) (w c)‖ ^ 2)) *
        (postW w : Measure (Torus d)) S := by
  classical
  have _hφ := hφ
  unfold qOutputLaw
  rw [Measure.sum_apply _ hS]
  simp only [Measure.smul_apply, smul_eq_mul, hfin, hpost, ofReal_prodAll_sq]
  rw [ENNReal.tsum_prod', tsum_eq_single (0 : Fin d → ℝ) (fun x hx => by simp [hx]),
    ENNReal.tsum_prod', tsum_eq_single (0 : Fin d → ℝ) (fun x hx => by simp [hx])]
  simp only [if_true, one_mul]

end GevreyGibbsSep.QI
end


