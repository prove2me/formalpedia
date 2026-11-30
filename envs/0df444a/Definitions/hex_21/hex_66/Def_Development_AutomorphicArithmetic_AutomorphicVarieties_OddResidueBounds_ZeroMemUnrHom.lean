-- Prove2me | Definitions.hex_21.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZeroMemUnrHom
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZeroMemUnrHom
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T11:26:55.06015+00:00
-- url     : https://prove2.me/theorems/216698bd-4cdb-4e64-9c19-b3ce30ff4e36
-- title:
--   Zero Mem Unr Hom
-- statement:
--   Definitions and structural lemmas for Zero Mem Unr Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/ZeroMemUnrHom.lean

import Definitions.hex_a9.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimeSetBoundDataOfPrimitiveChar
import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_6e.hex_5b.Thm_UpperTheory_V_galois_action_cohomology_mul
import Theorems.hex_b6.hex_c8.Thm_UpperTheory_V_galois_action_cohomology_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] UpperTheory.V.B5.dirOf_unit
attribute [local simp] UpperTheory.V.B5.ev_single


set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern
namespace UpperTheory.V.Odd
section Act
variable {Ω : Type} [Field Ω]
def CycLift (N : ℕ) (b : (ZMod N)ˣ) (σ : Ω ≃+* Ω) : Prop := ∀ x : Ω, x ^ N = 1 → σ x = x ^ (b : ZMod N).val
variable (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
def fixMu (N : ℕ) : Subgroup (G E Ω) where
  carrier := {g | ∀ x : Ω, x ^ N = 1 → g x = x}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb x hx := by rw [AlgEquiv.mul_apply, hb x hx, ha x hx]
  inv_mem' {a} ha x hx := a.symm_apply_eq.2 (ha x hx).symm
variable {E}
def IsCycAct (N : ℕ) (ρ : (ZMod N)ˣ →* (E ≃ₐ[ℚ] E)) : Prop :=
  ∀ (b : (ZMod N)ˣ) (σ : Ω ≃+* Ω), CycLift N b σ → IsLift (ρ b).toRingEquiv σ
abbrev Gq {N : ℕ} (ρ : (ZMod N)ˣ →* (E ≃ₐ[ℚ] E)) : Type := (ZMod N)ˣ ⧸ ρ.ker
def piQ {N : ℕ} (ρ : (ZMod N)ˣ →* (E ≃ₐ[ℚ] E)) : (ZMod N)ˣ →* Gq ρ := QuotientGroup.mk' _
variable {Ω} [IsAlgClosure E Ω] {l : ℕ} [Fact l.Prime]
def actHom (D : LData E Ω l) (e : ℤ) : Representation ℤ_[l] (E ≃ₐ[ℚ] E) (H1 (qzTw D e)) where
  toFun τ := galoisActionOnCohomology D e τ.toRingEquiv
  map_one' := galois_action_cohomology_one D e
  map_mul' a b := galois_action_cohomology_mul D e a.toRingEquiv b.toRingEquiv
def actRep (D : LData E Ω l) (e : ℤ) {N : ℕ} (ρ : (ZMod N)ˣ →* (E ≃ₐ[ℚ] E)) :
    Representation ℤ_[l] (Gq ρ) (H1 (qzTw D e)) :=
  (actHom D e).comp (QuotientGroup.kerLift ρ)
end Act
example (Ω : Type) [Field Ω] [Algebra ℚ Ω] (N : ℕ) : IsCycAct (E := ℚ) Ω N 1 := fun _ σ _ x => by simp
def UnrHom (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] (l : ℕ) : Set (G K Ω → ZMod l) :=
  {φ | IsLocallyConstant φ ∧ (∀ a b, φ (a * b) = φ a + φ b) ∧
    ∀ A : ValuationSubring Ω, ¬ A.valuation (l : Ω) < 1 → ∀ g ∈ Ine (F := K) A, φ g = 0}
def IsInt (l : ℕ) [Fact l.Prime] {Γ : Type} [CommGroup Γ] (z : MonoidAlgebra ℤ_[l] Γ) (y : MonoidAlgebra ℚ Γ) : Prop :=
  ∀ g, ((z.coeff g : ℤ_[l]) : ℚ_[l]) = ((y.coeff g : ℚ) : ℚ_[l])
section Psi
variable {E : Type} [Field E] [NumberField E] {l : ℕ} [Fact l.Prime]
def chiOf {N : ℕ} (ρ : (ZMod N)ˣ →* (E ≃ₐ[ℚ] E)) {O : Subalgebra ℤ_[l] (PadicAlgCl l)} (ψ : (E ≃ₐ[ℚ] E) →* Oˣ) :
    DirichletCharacter (PadicAlgCl l) N :=
  MulChar.ofUnitHom ((Units.map O.val.toRingHom.toMonoidHom).comp (ψ.comp ρ))
def alN {R : Type} [CommRing R] [Algebra ℚ R] {N : ℕ} (k : ℕ) (χ : DirichletCharacter R N) : R := (den N k : R) * Bprim k χ
def parE {N : ℕ} (ρ : (ZMod N)ˣ →* (E ≃ₐ[ℚ] E)) (k : ℕ) : Set (Subgroup (ZMod N)ˣ) := {K | ρ.ker ≤ K} ∩ parKer N k
variable (Ω : Type) [Field Ω] [Algebra E Ω] [Algebra ℚ Ω] [IsScalarTower ℚ E Ω] [Normal ℚ E]
def psiLen {O : Type} [CommRing O] [Algebra ℤ_[l] O] (e : ℕ) (ψ : (E ≃ₐ[ℚ] E) →* Oˣ) : ℕ∞ :=
  Module.length O (shaEig (twist₂ l (chiO ℚ Ω l O ^ (-(e : ℤ)))) l (galOf ℚ E Ω) ⊤
    ((ψ.comp (AlgEquiv.restrictNormalHom E)).comp (⊤ : Subgroup (G ℚ Ω)).subtype))
end Psi
def StickBound (C : ℝ) : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (N : ℕ), 0 < N →
    Nonempty (E →ₐ[ℚ] CyclotomicField N ℚ) → ∀ (l : ℕ) [Fact l.Prime] (D : LData E Ω l), Procyc E Ω l → ∀ e : ℕ, 1 ≤ e →
      minusLen D e ≠ ⊤ ∧ ((minusLen D e).toNat : ℝ) * Real.log l ≤
        C * l * (Module.finrank ℚ E : ℝ) ^ 2 * (e + 1) * Real.log ((e : ℝ) * l * N) ^ 2
def PsiBound : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [Algebra ℚ Ω] [IsScalarTower ℚ E Ω]
    [IsAlgClosure E Ω] [IsAlgClosure ℚ Ω] [IsAbelianGalois ℚ E] (N : ℕ) [NeZero N] (ρ : (ZMod N)ˣ →* (E ≃ₐ[ℚ] E)),
    IsCycAct Ω N ρ → ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ¬ l ∣ Module.finrank ℚ E →
    ∀ (O : Subalgebra ℤ_[l] (PadicAlgCl l)) [IsDiscreteValuationRing O] [Module.Finite ℤ_[l] O] (e : ℕ), 1 ≤ e →
    ∀ ψ : (E ≃ₐ[ℚ] E) →* Oˣ, chiOf ρ ψ (-1) = (-1) ^ (e + 1) →
    ∀ a : O, (a : PadicAlgCl l) = alN (e + 1) (chiOf ρ ψ) → psiLen (l := l) Ω e ψ ≤ IsDiscreteValuationRing.addVal O a
def PrimeBound : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (N : ℕ), 0 < N →
    Nonempty (E →ₐ[ℚ] CyclotomicField N ℚ) → ∀ (ld : ∀ (p : ℕ) [Fact p.Prime], LData E Ω p) (e : ℕ), 1 ≤ e →
      (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ¬ p ∣ Module.finrank ℚ E → minusLen (ld p) e ≠ ⊤) ∧
      ∀ S : Finset Nat.Primes, (∀ l ∈ S, (l : ℕ) ≠ 2 ∧ ¬ (l : ℕ) ∣ Module.finrank ℚ E) →
        ∑ l ∈ S, Real.log (l : ℕ) * ((@minusLen E Ω _ _ _ _ _ _ l ⟨l.2⟩ (@ld l ⟨l.2⟩) e).toNat : ℝ) ≤
          Module.finrank ℚ E * Real.log (bnd N (e + 1))
end UpperTheory.V.Odd
end


