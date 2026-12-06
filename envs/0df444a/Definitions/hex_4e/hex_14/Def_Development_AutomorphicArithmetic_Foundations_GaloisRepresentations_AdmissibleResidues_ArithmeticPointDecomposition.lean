-- Prove2me | Definitions.hex_4e.hex_14.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_ArithmeticPointDecomposition
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_ArithmeticPointDecomposition
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T20:16:49.676928+00:00
-- url     : https://prove2.me/theorems/4e141a20-5d8c-513a-9fe9-962449929332
-- title:
--   Arithmetic Point Decomposition
-- statement:
--   Definitions and structural lemmas for Arithmetic Point Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/ArithmeticPointDecomposition.lean

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_eb.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ArithmeticPointClassicality
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.GalN.V
section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime]
def PureW (ι : PadicAlgCl l ≃+* ℂ) (r : G ℚ Ω →* M4 (PadicAlgCl l)) : Prop :=
  ∃ (H : Subgroup (G ℚ Ω)) (M : ℕ), IsOpen (H : Set (G ℚ Ω)) ∧ M ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ M →
    ∀ A : ValuationSubring Ω, A.valuation (p : Ω) < 1 → ∀ (f : ℕ) (σ : G ℚ Ω), 0 < f → σ ∈ H → IsFrob A (p ^ f) σ →
      ∀ x ∈ (r σ).charpoly.roots, ∀ y ∈ (r σ).charpoly.roots, y ≠ 0 → ‖ι x‖ < (p : ℝ) ^ f * ‖ι y‖
end
section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.W UpperTheory.V.HV GlobalTheory.GalOfCusp Formalism.MainNotions.N Polynomial
variable {l : ℕ} [Fact l.Prime] {L Ω : Type} [Field L] [NumberField L] [IsCMField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω]
variable {s : HidaSetting l L Ω} {V : s.Lev} {c : Coef l} {n : ℕ} {r : Resid V.frame c.O n}
variable (B : UniversalOrdinaryDeterminantRing r) (ι : Qbar l ≃+* ℂ) (J : Ideal B.B)
def ArithmeticPointDecomposition : Prop :=
  ∀ (x : B.Pt) (h : s.Wt n), J ≤ RingHom.ker x → x.Arith h →
    ∃ ρ : G L Ω →* GL (Fin n) (Qbar l), Continuous ρ ∧ IsSSRep ρ ∧ x.IsRep ρ ∧
      ∃ (a : ℕ) (d m : Fin a → ℕ) (ρ' : ∀ i, G L Ω →* GL (Fin (d i)) (Qbar l)),
        (∀ i, 1 ≤ d i ∧ 1 ≤ m i ∧ Continuous (ρ' i)) ∧
        (∀ g, (mat ρ g).charpoly =
          ∏ i, ∏ j ∈ Finset.range (m i), (mat (Af.tw (ρ' i) (cycBar L Ω l ^ (-(j : ℤ)))) g).charpoly) ∧
        ((∀ i, m i = 1) → ∀ᶠ w : Plc L in Filter.cofinite, ∀ b : Multiset ℂ, Af.FrobEig ι ρ w b →
          ∀ z ∈ b, ∀ z' ∈ b, ‖z‖ < (normV w : ℝ) * ‖z'‖)
variable {B ι J}
end
end UpperTheory.GalN.V


