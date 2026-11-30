-- Prove2me | Definitions.hex_38.hex_df.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_TraceFormDualSystem
-- name    : Development_AbelianVarietyTheory_BlockTheory_JetGauges_TraceFormDualSystem
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:33:19.329508+00:00
-- url     : https://prove2.me/theorems/38df323a-b489-4a6a-921e-d2ceb48462e4
-- title:
--   Trace Form Dual System
-- statement:
--   Definitions and structural lemmas for Trace Form Dual System, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/TraceFormDualSystem.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
namespace GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem
variable (E : Type) [Field E] [NumberField E] [IsCMField E]
noncomputable abbrev bar (a : 𝓞 E) : 𝓞 E := IsCMField.ringOfIntegersComplexConj E a
theorem bar_bar (a : 𝓞 E) : bar E (bar E a) = a := by
  apply RingOfIntegers.ext
  simp [bar]
section Forms
variable (Y : Type) [AddCommGroup Y] [Module (𝓞 E) Y]
def balancedForms : Submodule ℝ (Y →+ Y →+ ℝ) where
  carrier := {β | (∀ x x', β x x' = β x' x) ∧
    ∀ (a : 𝓞 E) (x x' : Y), β (a • x) x' = β x (bar E a • x')}
  add_mem' := by
    rintro β γ ⟨h1, h2⟩ ⟨k1, k2⟩
    refine ⟨fun x x' => ?_, fun a x x' => ?_⟩
    · simp only [AddMonoidHom.add_apply]; rw [h1, k1]
    · simp only [AddMonoidHom.add_apply]; rw [h2, k2]
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  smul_mem' := by
    rintro c β ⟨h1, h2⟩
    refine ⟨fun x x' => ?_, fun a x x' => ?_⟩
    · simp only [AddMonoidHom.smul_apply]; rw [h1]
    · simp only [AddMonoidHom.smul_apply]; rw [h2]
variable {E Y}
noncomputable def quad (β : balancedForms E Y) (x : Y) : ℝ := β.1 x x / 2
def IsPosSemidef (β : balancedForms E Y) : Prop := ∀ x : Y, 0 ≤ β.1 x x
def IsPosDef (β : balancedForms E Y) : Prop :=
  ∀ (n : ℕ) (x : Fin n → Y), LinearIndependent ℤ x →
    ∀ t : Fin n → ℝ, t ≠ 0 → 0 < ∑ i, ∑ j, t i * t j * β.1 (x i) (x j)
variable (E Y)
structure Exponent where

  form : Module.Dual (𝓞 E) Y →+ Module.Dual (𝓞 E) Y →+ 𝓞 E
  smul_left : ∀ (a : 𝓞 E) y y', form (a • y) y' = a * form y y'
  hermitian : ∀ y y', form y' y = bar E (form y y')
  pos : ∀ (τ : E →+* ℂ) (y : Module.Dual (𝓞 E) Y), y ≠ 0 → 0 < (τ ((form y y : 𝓞 E) : E)).re
variable {E Y}
variable (E Y)
structure DualSystem where

  n : ℕ

  e : Fin n → Y

  y : Fin n → Module.Dual (𝓞 E) Y
  expand : ∀ x, ∑ j, y j x • e j = x
theorem nonempty_dualSystem [Module.Finite (𝓞 E) Y] [Module.Projective (𝓞 E) Y] :
    Nonempty (DualSystem E Y) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' (𝓞 E) Y
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  refine ⟨⟨n, fun j => f (fun k => if j = k then 1 else 0), fun j => LinearMap.proj j ∘ₗ s,
    fun x => ?_⟩⟩
  have hx : f (s x) = x := LinearMap.congr_fun hs x
  calc _ = f (s x) := (LinearMap.pi_apply_eq_sum_univ f (s x)).symm
    _ = x := hx
variable {E Y}
noncomputable def DualSystem.pairing (D : DualSystem E Y) (l : Exponent E Y)
    (β : balancedForms E Y) : ℝ :=
  (∑ j, ∑ k, β.1 (l.form (D.y j) (D.y k) • D.e j) (D.e k)) / 2
variable [Module.Finite (𝓞 E) Y] [Module.Projective (𝓞 E) Y]
noncomputable def pairing (l : Exponent E Y) (β : balancedForms E Y) : ℝ :=
  (Classical.choice (nonempty_dualSystem E Y)).pairing l β
def pairingValues (β : balancedForms E Y) : Set ℝ := Set.range fun l : Exponent E Y => pairing l β
def IsPhiC (β : balancedForms E Y) (r : ℝ) : Prop := IsLeast (pairingValues β) r
noncomputable def phiC (β : balancedForms E Y) (_hβ : IsPosSemidef β) : ℝ :=
  sInf (pairingValues β)
omit [Module.Finite (𝓞 E) Y] [Module.Projective (𝓞 E) Y] in

noncomputable def Exponent.ofFamily {ι : Type} [Fintype ι] (x : ι → Y)
    (hx : ∀ y : Module.Dual (𝓞 E) Y, (∀ i, y (x i) = 0) → y = 0) : Exponent E Y where
  form := AddMonoidHom.mk' (fun y => AddMonoidHom.mk' (fun y' => ∑ i, y (x i) * bar E (y' (x i)))
      (fun y' y'' => by simp [bar, mul_add, Finset.sum_add_distrib]))
    (fun y y'' => by ext y'; simp [add_mul, Finset.sum_add_distrib])
  smul_left a y y' := by simp [Finset.mul_sum, mul_assoc]
  hermitian y y' := by
    simp only [AddMonoidHom.mk'_apply]
    change _ = IsCMField.ringOfIntegersComplexConj E _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, mul_comm]
    exact congrArg _ (bar_bar E _).symm
  pos τ y hy := by
    have key : ∀ a : 𝓞 E, (τ ((a * bar E a : 𝓞 E) : E)).re = Complex.normSq (τ (a : E)) := by
      intro a
      have : ((a * bar E a : 𝓞 E) : E) = (a : E) * IsCMField.complexConj E (a : E) := by
        rw [← IsCMField.coe_ringOfIntegersComplexConj]; rfl
      rw [this, map_mul, IsCMField.complexEmbedding_complexConj, Complex.mul_conj,
        Complex.ofReal_re]
    simp only [AddMonoidHom.mk'_apply]
    have hs : (τ ((∑ i, y (x i) * bar E (y (x i)) : 𝓞 E) : E)).re
        = ∑ i, Complex.normSq (τ (y (x i) : E)) := by
      rw [← Finset.sum_congr rfl fun i _ => key (y (x i)), ← Complex.re_sum, ← map_sum]
      congr 2
      exact map_sum (algebraMap (𝓞 E) E) _ _
    rw [hs]
    by_contra hneg
    apply hy
    apply hx
    intro i
    have h0 : ∑ i, Complex.normSq (τ (y (x i) : E)) = 0 :=
      le_antisymm (not_lt.mp hneg) (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp h0 i
      (Finset.mem_univ i)
    rw [Complex.normSq_eq_zero, map_eq_zero] at hi
    exact Subtype.ext hi
end Forms
noncomputable def traceForm : balancedForms E (𝓞 E) :=
  ⟨AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
      (fun x' => ∑ τ : E →+* ℂ, (τ (algebraMap (𝓞 E) E x) * starRingEnd ℂ (τ (algebraMap (𝓞 E) E x'))).re)
      (fun _ _ => by simp [mul_add, Finset.sum_add_distrib]))
    (fun _ _ => by ext; simp [add_mul, Finset.sum_add_distrib]), by
    refine ⟨fun x x' => ?_, fun a x x' => ?_⟩
    · simp only [AddMonoidHom.mk'_apply]
      refine Finset.sum_congr rfl fun τ _ => ?_
      simp [mul_comm]
    · simp only [AddMonoidHom.mk'_apply]
      refine Finset.sum_congr rfl fun τ _ => ?_
      have : algebraMap (𝓞 E) E (bar E a) = IsCMField.complexConj E (algebraMap (𝓞 E) E a) :=
        IsCMField.coe_ringOfIntegersComplexConj E a
      rw [smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_mul, this, map_mul,
        IsCMField.complexEmbedding_complexConj, map_mul, Complex.conj_conj]
      congr 1
      ring⟩
end GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem


