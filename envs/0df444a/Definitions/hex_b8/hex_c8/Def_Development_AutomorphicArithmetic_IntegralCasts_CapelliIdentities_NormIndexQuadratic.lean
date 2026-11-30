-- Prove2me | Definitions.hex_b8.hex_c8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormIndexQuadratic
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormIndexQuadratic
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:54:33.347602+00:00
-- url     : https://prove2.me/theorems/b8c800ee-4d7a-5c4c-8a96-ca9ddf1d50c7
-- title:
--   Norm Index Quadratic
-- statement:
--   Definitions and structural lemmas for Norm Index Quadratic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/NormIndexQuadratic.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
@[reducible] noncomputable def UpperTheory.Reformulated.B.NormIndexQuadratic.Pl :
    (F : Type) → [Field F] → Type :=
    fun (F : Type) [Field F] ↦ IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)
@[reducible] noncomputable def UpperTheory.Reformulated.B.NormIndexQuadratic.Kv :
    {F : Type} → [inst : Field F] → [NumberField F] → UpperTheory.Reformulated.B.NormIndexQuadratic.Pl F → Type :=
    fun {F : Type} [Field F] [NumberField F] (v : UpperTheory.Reformulated.B.NormIndexQuadratic.Pl F) ↦
      IsDedekindDomain.HeightOneSpectrum.adicCompletion F v
@[reducible] noncomputable def UpperTheory.Reformulated.B.NormIndexQuadratic.cv :
    {F : Type} → [inst : Field F] → [inst_1 : NumberField F] → (v : UpperTheory.Reformulated.B.NormIndexQuadratic.Pl F) → F →+* UpperTheory.Reformulated.B.NormIndexQuadratic.Kv v :=
    fun {F : Type} [Field F] [NumberField F] (v : UpperTheory.Reformulated.B.NormIndexQuadratic.Pl F) ↦ Algebra.algebraMap F (UpperTheory.Reformulated.B.NormIndexQuadratic.Kv v)
section aux
open IsDedekindDomain NumberField Module
open scoped WithZero
namespace UpperTheory.Reformulated.B.NormIndexQuadratic
section loc
variable {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰)
lemma v_nat (n : ℕ) : v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; exact v.map_add_le ih (by simp)
lemma v_two : v (2 : K) ≤ 1 := by simpa using v_nat v 2
lemma v_four : v (4 : K) ≤ 1 := by simpa using v_nat v 4
lemma v_eq_one {x : K} (h : v (x - 1) < 1) : v x = 1 := by
  have := v.map_one_add_of_lt h
  simpa using this
variable [CharZero K]
def near (c : K) (h0 : c ≠ 0) (h1 : v c ≤ 1) : Subgroup Kˣ where
  carrier := {x | v ((x : K) - 1) < v c}
  one_mem' := by simpa [zero_lt_iff] using h0
  mul_mem' := by
    intro a b ha hb
    have h : ((a * b : Kˣ) : K) - 1 = a * (b - 1) + (a - 1) := by push_cast; ring
    simp only [Set.mem_setOf_eq] at *
    rw [h]
    refine v.map_add_lt ?_ ha
    rwa [map_mul, v_eq_one v (ha.trans_le h1), one_mul]
  inv_mem' := by
    intro a ha
    have h : ((a⁻¹ : Kˣ) : K) - 1 = - ((a : K)⁻¹ * (a - 1)) := by push_cast; field_simp; ring
    simp only [Set.mem_setOf_eq] at *
    rwa [h, v.map_neg, map_mul, map_inv₀, v_eq_one v (ha.trans_le h1), inv_one, one_mul]
def near2 : Subgroup Kˣ := near v 2 two_ne_zero (v_two v)
def near4 : Subgroup Kˣ := near v 4 (by norm_num) (v_four v)
def Qv : Subgroup Kˣ := near4 v ⊔ (powMonoidHom 2).range
omit [CharZero K] in
def Nm (θ : K) : Subgroup Kˣ where
  carrier := {x | ∃ a b : K, (x : K) = a ^ 2 - θ * b ^ 2}
  one_mem' := ⟨1, 0, by simp⟩
  mul_mem' := by
    rintro x y ⟨a, b, h⟩ ⟨c, d, h'⟩
    exact ⟨a * c + θ * b * d, a * d + b * c, by push_cast; rw [h, h']; ring⟩
  inv_mem' := by
    rintro x ⟨a, b, h⟩
    refine ⟨a / x, b / x, ?_⟩
    have := x.ne_zero
    push_cast
    field_simp
    exact h
def LN (θ : K) : Subgroup Kˣ := Nm θ ⊔ near4 v
def Irr (ρ : K) : Prop := v ρ ≤ 1 ∧ ∀ X : K, v X ≤ 1 → v (X ^ 2 + X - ρ) = 1
end loc
section nf
variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
noncomputable def ev : ℕ := (- WithZero.log (v.valuation K 2)).toNat
def Wv : Subgroup Kˣ where
  carrier := {x | v.valuation K x = 1}
  one_mem' := by simp
  mul_mem' := by intro a b ha hb; simp_all
  inv_mem' := by intro a ha; simp_all
end nf
section su
variable {K : Type*} [Field K] [NumberField K]
def US (S : Finset (HeightOneSpectrum (𝓞 K))) : Subgroup Kˣ where
  carrier := {x | ∀ v ∉ S, v.valuation K x = 1}
  one_mem' := by simp
  mul_mem' := by intro a b ha hb v hv; simp [ha v hv, hb v hv]
  inv_mem' := by intro a ha v hv; simp [ha v hv]
def Good (S : Finset (HeightOneSpectrum (𝓞 K))) : Prop :=
  (∀ v ∉ S, v.valuation K 2 = 1) ∧ ∀ I : Ideal (𝓞 K), I ≠ ⊥ → ∃ c ∈ I, c ≠ 0 ∧
    ∀ v ∉ S, ∀ a ∈ I, v.valuation K (algebraMap _ K a) ≤ v.valuation K (algebraMap _ K c)
end su
section ext
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
end ext
section ct
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
end ct
section glob
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
end glob
end UpperTheory.Reformulated.B.NormIndexQuadratic
end aux


