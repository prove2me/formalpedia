-- Prove2me | Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:05:33.383178+00:00
-- url     : https://prove2.me/theorems/d594f127-ff3f-4a23-a882-1e2ac0596005
-- title:
--   Nonempty Finite Roots Of Bimul
-- statement:
--   Definitions and structural lemmas for Nonempty Finite Roots Of Bimul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyFiniteRootsOfBimul.lean

import Mathlib
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear
import Theorems.hex_ab.hex_41.Thm_GlobalTheory_Forms_IsBalanced_add_of_add_star
import Theorems.hex_f1.hex_f2.Thm_GlobalTheory_Forms_IsBalanced_right
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv


set_option autoImplicit false
open TensorProduct
namespace GlobalTheory.Forms
section Projective
variable (O : Type*) [CommRing O] (X : Type*) [AddCommGroup X] [Module O X]
end Projective
section Lift
variable {O : Type*} [CommRing O] [StarRing O] {X : Type*} [AddCommGroup X] [Module O X]
def pairForm (f g : X →ₗ[O] O) : Bil X O :=
  LinearMap.mk₂ ℤ (fun y x => f y * star (g x) + f x * star (g y))
    (fun _ _ _ => by simp only [map_add, star_add]; ring)
    (fun n _ _ => by simp only [map_zsmul, zsmul_eq_mul, star_mul, star_intCast]; ring)
    (fun _ _ _ => by simp only [map_add, star_add]; ring)
    (fun n _ _ => by simp only [map_zsmul, zsmul_eq_mul, star_mul, star_intCast]; ring)
@[simp] theorem pairForm_apply (f g : X →ₗ[O] O) (y x : X) :
    pairForm f g y x = f y * star (g x) + f x * star (g y) := rfl
theorem pairForm_mem_balForms (f g : X →ₗ[O] O) : pairForm f g ∈ balForms ℤ O X O :=
  ⟨fun y x => by simp only [pairForm_apply]; ring, fun a y x => by
    simp only [pairForm_apply, map_smul, smul_eq_mul, star_mul, star_star]; ring⟩
theorem exists_universal_pi {w : O} (hw : w + star w = 1) [Module.Finite O X]
    [Module.Projective O X] :
    ∃ (n : ℕ) (Φ : Bil X (Fin n × Fin n → O)), Φ ∈ balForms ℤ O X (Fin n × Fin n → O) ∧
      ∃ e : Fin n → X, ∀ {B : Type*} [AddCommGroup B] (τ : Bil X B), τ ∈ balForms ℤ O X B →
        ∀ y x, τ y x = ∑ ij : Fin n × Fin n, τ ((w * Φ y x ij) • e ij.1) (e ij.2) := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective O X
  let c : Fin n → X →ₗ[O] O := fun i => LinearMap.proj i ∘ₗ g
  let e : Fin n → X := fun i => f (Pi.single i 1)
  have he (x : X) : ∑ i, c i x • e i = x := by
    have h1 : f (g x) = x := congr($hfg x)
    conv_rhs => rw [← h1, pi_eq_sum_univ' (g x), map_sum]
    simp [c, e]
  let Φ : Bil X (Fin n × Fin n → O) :=
    LinearMap.mk₂ ℤ (fun y x ij => pairForm (c ij.1) (c ij.2) y x)
      (fun _ _ _ => by ext; simp only [map_add, LinearMap.add_apply, Pi.add_apply])
      (fun _ _ _ => by ext; simp only [map_zsmul, LinearMap.smul_apply, Pi.smul_apply])
      (fun _ _ _ => by ext; simp only [map_add, Pi.add_apply])
      (fun _ _ _ => by ext; simp only [map_zsmul, Pi.smul_apply])
  refine ⟨n, Φ, ⟨fun y x => funext fun ij => (pairForm_mem_balForms _ _).1 y x,
    fun a y x => funext fun ij => (pairForm_mem_balForms _ _).2 a y x⟩, e, ?_⟩
  intro B _ τ hτ
  have key (y x : X) : ∑ ij : Fin n × Fin n,
      τ ((w * (c ij.1 y * star (c ij.2 x))) • e ij.1) (e ij.2) = τ (w • y) x := by
    conv_rhs => rw [← he y, ← he x]
    rw [Fintype.sum_prod_type, Finset.smul_sum, map_sum τ, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hτ.2.right, smul_smul, smul_smul]
    congr 3
    ring
  intro y x
  have h (ij : Fin n × Fin n) : τ ((w * Φ y x ij) • e ij.1) (e ij.2) =
      τ ((w * (c ij.1 y * star (c ij.2 x))) • e ij.1) (e ij.2) +
        τ ((w * (c ij.1 x * star (c ij.2 y))) • e ij.1) (e ij.2) := by
    rw [← LinearMap.add_apply, ← map_add, ← add_smul, ← mul_add]
    rfl
  simp only [h, Finset.sum_add_distrib, key]
  rw [hτ.1 (w • x) y, add_comm, hτ.2.add_of_add_star hw]
theorem balRel_eq_span {w : O} (hw : w + star w = 1) [Module.Finite O X]
    [Module.Projective O X] [Module.IsTorsionFree ℤ O] :
    balRel O X = Submodule.span ℤ
      {z : SymSq X | ∃ (a : O) (y x : X), z = SymSq.mk (a • y) x - SymSq.mk y (star a • x)} := by
  refine le_antisymm (fun z hz => ?_) fun z hz => mem_balRel.2 ⟨1, one_ne_zero, by rwa [one_smul]⟩
  set R := Submodule.span ℤ
      {z : SymSq X | ∃ (a : O) (y x : X), z = SymSq.mk (a • y) x - SymSq.mk y (star a • x)}
  obtain ⟨n, Φ, hΦ, e, h⟩ := exists_universal_pi (X := X) hw
  let τ : Bil X (SymSq X ⧸ R) := SymSq.mk.compr₂ R.mkQ
  have hτ : τ ∈ balForms ℤ O X (SymSq X ⧸ R) :=
    ⟨fun y x => congrArg R.mkQ (SymSq.mk_comm y x), fun a y x =>
      (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨a, y, x, rfl⟩)⟩
  let r : (Fin n × Fin n → O) →ₗ[ℤ] SymSq X ⧸ R :=
    ∑ ij : Fin n × Fin n, τ.flip (e ij.2) ∘ₗ
      ((LinearMap.toSpanSingleton O X (e ij.1)) ∘ₗ LinearMap.mulLeft O w ∘ₗ
        LinearMap.proj ij).restrictScalars ℤ
  have h1 : R.mkQ = r ∘ₗ BalSq.lift ℤ O X _ ⟨Φ, hΦ⟩ ∘ₗ (balRel O X).mkQ := by
    refine SymSq.hom_ext fun y x => ?_
    change τ y x = r (Φ y x)
    rw [h τ hτ, LinearMap.sum_apply]
    rfl
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, h1, LinearMap.comp_apply,
    LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hz, map_zero,
    map_zero]
theorem BalSq.exists_lift {w : O} (hw : w + star w = 1) [Module.Finite O X]
    [Module.Projective O X] [Module.IsTorsionFree ℤ O] {B : Type*} [AddCommGroup B] {τ : Bil X B}
    (hτ : τ ∈ balForms ℤ O X B) :
    ∃ l : BalSq O X →ₗ[ℤ] B, ∀ y x, l (BalSq.mk O y x) = τ y x := by
  refine ⟨(balRel O X).liftQ (SymSq.lift ℤ X B ⟨τ, hτ.1⟩) ?_, fun _ _ => rfl⟩
  rw [balRel_eq_span hw, Submodule.span_le]
  rintro _ ⟨a, y, x, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
  exact sub_eq_zero.2 (hτ.2 a y x)
variable (O X) in

def balTensorRel : AddSubgroup (X ⊗[ℤ] X) :=
  AddSubgroup.closure
    ({z | ∃ (a : O) (y x : X), z = (a • y) ⊗ₜ x - y ⊗ₜ (star a • x)} ∪
      {z | ∃ y x : X, z = y ⊗ₜ x - x ⊗ₜ y})
variable (O) in

def balTensorMk : Bil X ((X ⊗[ℤ] X) ⧸ balTensorRel O X) :=
  LinearMap.mk₂ ℤ (fun y x => QuotientAddGroup.mk' (balTensorRel O X) (y ⊗ₜ x))
    (fun _ _ _ => by rw [add_tmul, map_add])
    (fun n y y' => by rw [← map_zsmul]; rfl)
    (fun _ _ _ => by rw [tmul_add, map_add])
    (fun n y y' => by rw [← map_zsmul, ← smul_tmul]; rfl)
variable (O X) in
theorem balTensorMk_mem_balForms :
    balTensorMk O ∈ balForms ℤ O X ((X ⊗[ℤ] X) ⧸ balTensorRel O X) :=
  ⟨fun y x => QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.subset_closure (Or.inr ⟨y, x, rfl⟩)),
    fun a y x =>
      QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.subset_closure (Or.inl ⟨a, y, x, rfl⟩))⟩
def balTensorLift {B : Type*} [AddCommGroup B] (τ : balForms ℤ O X B) :
    (X ⊗[ℤ] X) ⧸ balTensorRel O X →+ B :=
  QuotientAddGroup.lift _ (TensorProduct.lift τ.1).toAddMonoidHom <|
    (AddSubgroup.closure_le _).2 <| by
      rintro _ (⟨a, y, x, rfl⟩ | ⟨y, x, rfl⟩) <;>
        rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub]
      · exact sub_eq_zero.2 (τ.2.2 a y x)
      · exact sub_eq_zero.2 (τ.2.1 y x)
@[simp] theorem balTensorLift_mk {B : Type*} [AddCommGroup B] (τ : balForms ℤ O X B) (y x : X) :
    balTensorLift τ (balTensorMk O y x) = (τ : Bil X B) y x := rfl
theorem balTensor_hom_ext {B : Type*} [AddCommGroup B]
    {f g : (X ⊗[ℤ] X) ⧸ balTensorRel O X →+ B}
    (h : ∀ y x, f (balTensorMk O y x) = g (balTensorMk O y x)) : f = g := by
  refine AddMonoidHom.ext fun z => ?_
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul y x => exact h y x
  | add x y hx hy => simp only [map_add, hx, hy]
theorem balTensorLift_bijective {w : O} (hw : w + star w = 1) [Module.Finite O X]
    [Module.Projective O X] [Module.IsTorsionFree ℤ O] :
    Function.Bijective (balTensorLift ⟨BalSq.mk O, BalSq.mk_mem_balForms O X⟩) := by
  obtain ⟨l, hl⟩ := BalSq.exists_lift hw (balTensorMk_mem_balForms O X)
  set F := balTensorLift ⟨BalSq.mk O, BalSq.mk_mem_balForms O X⟩
  have h1 : l.toAddMonoidHom.comp F = AddMonoidHom.id _ := balTensor_hom_ext hl
  have h2 : F.toIntLinearMap ∘ₗ l = LinearMap.id := BalSq.hom_ext fun y x => by
    change F (l (BalSq.mk O y x)) = _
    rw [hl]
    rfl
  exact Function.bijective_iff_has_inverse.2 ⟨l, fun z => congr($h1 z), fun z => congr($h2 z)⟩
noncomputable def balTensorEquiv {w : O} (hw : w + star w = 1) [Module.Finite O X]
    [Module.Projective O X] [Module.IsTorsionFree ℤ O] :
    ((X ⊗[ℤ] X) ⧸ balTensorRel O X) ≃+ BalSq O X :=
  AddEquiv.ofBijective _ (balTensorLift_bijective hw)
@[simp] theorem balTensorEquiv_mk {w : O} (hw : w + star w = 1) [Module.Finite O X]
    [Module.Projective O X] [Module.IsTorsionFree ℤ O] (y x : X) :
    balTensorEquiv hw (balTensorMk O y x) = BalSq.mk O y x := rfl
def bilOfMul {X G : Type*} [AddCommGroup X] [CommGroup G] (t : X → X → G)
    (h₁ : ∀ y y' x, t (y + y') x = t y x * t y' x) (h₂ : ∀ y x x', t y (x + x') = t y x * t y x') :
    Bil X (Additive G) :=
  (AddMonoidHom.mk' (fun y => (AddMonoidHom.mk' (fun x => Additive.ofMul (t y x))
    (h₂ y)).toIntLinearMap) fun y y' => LinearMap.ext fun x => h₁ y y' x).toIntLinearMap
@[simp] theorem bilOfMul_apply {X G : Type*} [AddCommGroup X] [CommGroup G] (t : X → X → G)
    (h₁ : ∀ y y' x, t (y + y') x = t y x * t y' x) (h₂ : ∀ y x x', t y (x + x') = t y x * t y x')
    (y x : X) : bilOfMul t h₁ h₂ y x = Additive.ofMul (t y x) := rfl
noncomputable def expTwoPiI : ℂ →+ Additive ℂˣ :=
  AddMonoidHom.mk' (fun z => Additive.ofMul
    (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * z)) (Complex.exp_ne_zero _)))
    fun z z' => Units.ext <| by
      change Complex.exp _ = Complex.exp _ * Complex.exp _
      rw [← Complex.exp_add, mul_add]
end Lift
end GlobalTheory.Forms


