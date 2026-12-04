-- Prove2me | Definitions.hex_49.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicCases_SymplecticGSp4
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicCases_SymplecticGSp4
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T10:06:42.292406+00:00
-- url     : https://prove2.me/theorems/49a2f10c-4a97-5702-828d-3cb601507e4e
-- title:
--   Symplectic GSp4
-- statement:
--   Definitions and structural lemmas for Symplectic GSp4, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicCases/SymplecticGSp4.lean

import Definitions.hex_2e.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_DecompSigmaOrd
import Definitions.hex_5a.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CongruenceNumberRankThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.Top
namespace UpperTheory.V.Aut
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l}
structure OfChar (D : Raw Ω c) (e : ℕ) {N : ℕ} [NeZero N] (ψ : DirichletCharacter c.O N) (n' p₁ m₀ : ℕ) : Prop where
  e_eq : D.e = e
  psi : D.ψ = Chr.dirG ℚ Ω ψ
  S_eq : D.S = (2 * l * N * p₁).primeFactors
  xi : ∃ (_ : NeZero p₁) (ξ' : DirichletCharacter c.O (2 ^ n')) (ξ₀ : DirichletCharacter c.O p₁), ξ'.IsPrimitive ∧ ξ' (-1) = -1 ∧
    orderOf ξ₀ = m₀ ∧ D.ξ = Chr.dirG ℚ Ω ξ₀ * Chr.dirG ℚ Ω ξ'
def OfCase (D : Raw Ω c) (h : Host) (e : ℕ) (ψ : DirichletCharacter c.O h.N) : Prop :=
  (h.CaseII l e ψ ∧ OfChar D e ψ (h.nII l ψ) 1 1) ∨ (h.CaseIII l e ψ ∧ OfChar D e ψ (h.nIII l ψ) (pOne h.chi) (orderOf ψ))
def IsAut4 (ι : PadicAlgCl l ≃+* ℂ) (r : G ℚ Ω →* M4 (PadicAlgCl l)) : Prop := Af.IsAutQ ι r.toHomUnits
def Sp4In : Prop :=
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (h : Host) (t : ℕ), h.Big t →
    ∀ (l : ℕ) [Fact l.Prime] (c : Coef l) (e : ℕ), l ≠ 2 → 0 < e → e < t → ∀ ψ ∈ h.X c e, ∀ D : Raw Ω c, D.Good → OfCase D h e ψ →
      D.Fin0 ∧ D.NoEnd ∧ ∃ ι : PadicAlgCl l ≃+* ℂ, D.AllIrr (IsAut4 ι)
end UpperTheory.V.Aut
end


