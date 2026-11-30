-- Prove2me | Definitions.hex_25.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenericFibreLinearEquations
-- name    : Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenericFibreLinearEquations
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:03:40.314001+00:00
-- url     : https://prove2.me/theorems/25bf3ba5-d9ff-57b4-b6d9-eacb3abd2750
-- title:
--   Generic Fibre Linear Equations
-- statement:
--   Definitions and structural lemmas for Generic Fibre Linear Equations, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/GenericFibreLinearEquations.lean

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_2c.hex_52.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsBlockMapDrop
import Definitions.hex_37.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_AlgebraicIndependentLinearForms
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_d6.hex_47.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_SwapLoc_IsLocData_map_eq_zero_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.Top.FlDeg
theorem exists_int_poly {σ : Type} (p : MvPolynomial σ ℚ) :
    ∃ (n : ℤ) (f : MvPolynomial σ ℤ), n ≠ 0 ∧ map (Int.castRingHom ℚ) f = C (n : ℚ) * p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, C a.num, by exact_mod_cast a.den_ne_zero, ?_⟩
    rw [map_C, ← C_mul]
    congr 1
    simp [Rat.den_mul_eq_num]
  | add p q hp hq =>
    obtain ⟨n, f, hn, hf⟩ := hp
    obtain ⟨m, g, hm, hg⟩ := hq
    refine ⟨n * m, C m * f + C n * g, mul_ne_zero hn hm, ?_⟩
    simp only [map_add, map_mul, hf, hg, map_C, Int.coe_castRingHom, Int.cast_mul]
    ring
  | mul_X p i hp =>
    obtain ⟨n, f, hn, hf⟩ := hp
    exact ⟨n, f * X i, hn, by simp only [map_mul, hf, map_X]; ring⟩
theorem map_aeval_int {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : σ → A)
    (f : MvPolynomial σ ℤ) : φ (aeval x f) = aeval (fun i => φ (x i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]
theorem exists_int_value {σ E : Type} [Field E] [Algebra ℚ E] (x : σ → E) (p : MvPolynomial σ ℚ) :
    ∃ (n : ℤ) (f : MvPolynomial σ ℤ), n ≠ 0 ∧ aeval x f = (n : E) * aeval x p := by
  obtain ⟨n, f, hn, hf⟩ := exists_int_poly p
  refine ⟨n, f, hn, ?_⟩
  have h := congrArg (aeval x) hf
  have h2 : aeval x (map (Int.castRingHom ℚ) f) = aeval x f := aeval_map_algebraMap (R := ℤ) ℚ x f
  rw [h2, map_mul, aeval_C] at h
  simpa using h
theorem exists_quot {σ E : Type} [Field E] [Algebra ℚ E] [CharZero E] (x : σ → E) (c : E)
    (hc : c ∈ IntermediateField.adjoin ℚ (Set.range x)) :
    ∃ f g : MvPolynomial σ ℤ, aeval x g ≠ 0 ∧ c = aeval x f / aeval x g := by
  obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x c).1 hc
  by_cases hq : aeval x q = 0
  · exact ⟨0, 1, by simp, by simp [hpq, hq]⟩
  obtain ⟨n, f, hn, hf⟩ := exists_int_value x p
  obtain ⟨m, g, hm, hg⟩ := exists_int_value x q
  have hn' : (n : E) ≠ 0 := by exact_mod_cast hn
  have hm' : (m : E) ≠ 0 := by exact_mod_cast hm
  refine ⟨(m : MvPolynomial σ ℤ) * f, (n : MvPolynomial σ ℤ) * g, ?_, ?_⟩
  · simp only [map_mul, map_intCast, hg]
    exact mul_ne_zero hn' (mul_ne_zero hm' hq)
  · simp only [map_mul, map_intCast, hf, hg, hpq]
    field_simp
section Gen
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
def genOf (E : Type) [Field E] [Algebra ℚ E] [CharZero E] (v : (Σ k, ι k) → (Σ k', ι' k')) (P' : Ideal (MRing ι'))
    (x' : (Σ k', ι' k') → E) (h : RingHom.ker (aeval x' : MRing ι' →ₐ[ℤ] E) = P') : GenFibre v P' where
  Φ := IntermediateField.adjoin ℚ (Set.range (x' ∘ v))
  Φ' := E
  x := fun p => ⟨x' (v p), IntermediateField.subset_adjoin _ _ ⟨p, rfl⟩⟩
  x' := x'
  ker_x := by
    ext f
    rw [RingHom.mem_ker, imageZ, Ideal.mem_comap, ← h, RingHom.mem_ker]
    have e := map_aeval_int (algebraMap (IntermediateField.adjoin ℚ (Set.range (x' ∘ v))) E)
      (fun p => ⟨x' (v p), IntermediateField.subset_adjoin _ _ ⟨p, rfl⟩⟩) f
    have e2 : aeval x' ((rename v : MRing ι →ₐ[ℤ] MRing ι').toRingHom f) = aeval (x' ∘ v) f :=
      aeval_rename v x' f
    rw [e2, ← map_eq_zero_iff _ (algebraMap (IntermediateField.adjoin ℚ (Set.range (x' ∘ v))) E).injective, e]
    rfl
  gen := by
    intro c
    obtain ⟨f, g, hg, hc⟩ := exists_quot (x' ∘ v) c.1 c.2
    have e := fun f => map_aeval_int (algebraMap (IntermediateField.adjoin ℚ (Set.range (x' ∘ v))) E)
      (fun p => ⟨x' (v p), IntermediateField.subset_adjoin _ _ ⟨p, rfl⟩⟩) f
    refine ⟨f, g, ?_, ?_⟩
    · intro h0
      apply hg
      have := e g
      rw [h0, map_zero] at this
      exact this.symm
    · apply (algebraMap (IntermediateField.adjoin ℚ (Set.range (x' ∘ v))) E).injective
      rw [map_div₀, e, e]
      exact hc
  genericFibre_ker_target := h
  compat := fun _ => rfl
end Gen
section Flag
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (K : Type)
abbrev GRing : Type := MvPolynomial (Ψ × Fin N × Fin N) ℚ
def minorPolynomial (τ : Ψ) (r : ℕ) (hr : r ≤ N) (A : Fin r → Fin N) : GRing Ψ N :=
  Matrix.det (Matrix.of fun a b : Fin r => (X (τ, Fin.castLE hr a, A b) : GRing Ψ N))
abbrev CF : Type := FractionRing (MvPolynomial K (ΩFl Ψ N))
def thF : GRing Ψ N →+* CF Ψ N K :=
  (algebraMap (ΩFl Ψ N) (CF Ψ N K)).comp (algebraMap (GRing Ψ N) (ΩFl Ψ N))
variable {K} in

def tF (k : K) : CF Ψ N K := algebraMap (MvPolynomial K (ΩFl Ψ N)) (CF Ψ N K) (X k)
variable {Ψ N K}
def xP (j : K → FlBlock Ψ N) (p : Σ k, PIdx j k) : CF Ψ N K :=
  thF Ψ N K (minorPolynomial Ψ N (j p.1).1 ((j p.1).2 + 1) (step_le _) p.2.1) * tF Ψ N p.1
variable (Ψ N K) in

def eF : K ⊕ (Ψ × Fin N × Fin N) → CF Ψ N K :=
  Sum.elim (tF Ψ N) (fun v => thF Ψ N K (X v))
def rowF (j : K → FlBlock Ψ N) (k₀ : K) : Fin N :=
  ⟨(j k₀).2, Nat.lt_of_lt_of_le (j k₀).2.2 (Nat.sub_le _ _)⟩
def specF (j : K → FlBlock Ψ N) (k₀ : K) : Option (Fin N) → K ⊕ (Ψ × Fin N × Fin N)
  | none => Sum.inl k₀
  | some c => Sum.inr ((j k₀).1, rowF j k₀, c)
abbrev restF (j : K → FlBlock Ψ N) (k₀ : K) : IntermediateField ℚ (CF Ψ N K) :=
  IntermediateField.adjoin ℚ (eF Ψ N K '' (Set.range (specF j k₀))ᶜ)
abbrev PhiF (j : K → FlBlock Ψ N) (k₀ : K) : IntermediateField ℚ (CF Ψ N K) :=
  IntermediateField.adjoin ℚ (Set.range (xP j ∘ dropV j k₀))
def uF (j : K → FlBlock Ψ N) (k₀ : K) (w : CF Ψ N K) (c : Fin N) : CF Ψ N K :=
  thF Ψ N K (X ((j k₀).1, rowF j k₀, c)) * tF Ψ N k₀ * w⁻¹
end Flag
end GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin


