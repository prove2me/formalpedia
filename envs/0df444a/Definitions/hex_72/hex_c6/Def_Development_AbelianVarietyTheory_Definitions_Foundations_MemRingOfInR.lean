-- Prove2me | Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T11:12:54.52482+00:00
-- url     : https://prove2.me/theorems/72c6cc3e-860f-4e1f-8346-3e41ac364df8
-- title:
--   Mem Ring Of In R
-- statement:
--   Definitions and structural lemmas for Mem Ring Of In R, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MemRingOfInR.lean

import Mathlib
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_86.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExpUpper
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups
open GlobalTheory.QFam GlobalTheory.KZ
open ReciprocityTheory.ChartRestriction.L1 (DD jT)
namespace GlobalTheory.FN
def Lv (E : Subring ℂ) (N w : ℕ) (f : ℍ → ℂ) : Prop :=
  (∀ γ ∈ CongruenceSubgroup.Gamma N, ∀ τ : ℍ, f (γ • τ) = f τ) ∧
    ∀ γ : SL(2, ℤ), QAll (· ∈ E) N fun τ => DD τ ^ w * f (γ • τ)
def InR (E : Subring ℂ) (f : ℍ → ℂ) : Prop := ∃ N w : ℕ, 0 < N ∧ Lv E N w f
def ring (E : Subring ℂ) : Subring (ℍ → ℂ) := Subring.closure {f | InR E f}
def up (f : ℍ → ℂ) : ℂ → ℂ := fun z => f (UpperHalfPlane.ofComplex z)
def germ (f : ℍ → ℂ) : Mero := ((up f : ℂ → ℂ) : Mero)
def cmp (g : GQ) (f : ℍ → ℂ) : ℍ → ℂ := fun τ => up f (mob g τ)
def HS {Ω : Type} [Field Ω] (ε : Ω →+* ℂ) (C : ℝ) (φ : ℂ → ℂ) (h : HahnSeries ℚ Ω) : Prop :=
  ∀ z : ℂ, C < z.im →
    HasSum (fun r : ℚ => ε (h.coeff r) * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * z)) (φ z)
def Den {Ω : Type} [Field Ω] (h : HahnSeries ℚ Ω) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ r : ℚ, h.coeff r ≠ 0 → ∃ n : ℤ, r = (n : ℚ) / N
def IsExp {Ω : Type} [Field Ω] (ε : Ω →+* ℂ) (f : ℍ → ℂ) (h : HahnSeries ℚ Ω) : Prop :=
  Den h ∧ ∃ C : ℝ, HS ε C (up f) h
def Cong (M : ℕ) (d : ℤ) (γ γ' : SL(2, ℤ)) : Prop :=
  (en γ' 0 0 : ZMod M) = en γ 0 0 ∧ (en γ' 0 1 : ZMod M) = d * en γ 0 1 ∧
    (d : ZMod M) * en γ' 1 0 = en γ 1 0 ∧ (en γ' 1 1 : ZMod M) = en γ 1 1
def IsStd {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} (T : Tower Ω ε) : Prop := T.an T.jK = germ jT
structure Frac (Ω : Type) [Field Ω] [Algebra ℚ Ω] (ε : Ω →+* ℂ) where

  K : Type
  [fld : Field K]
  [alg : Algebra Ω K]

  io : ring ε.range →+* K
  io_inj : Function.Injective io
  io_surj : ∀ f : K, ∃ a b : ring ε.range, b ≠ 0 ∧ f * io b = io a
  io_c : ∀ (c : Ω) (a : ring ε.range), (a : ℍ → ℂ) = (fun _ => ε c) → io a = algebraMap Ω K c

  exp : K →ₐ[Ω] HahnSeries ℚ Ω
  exp_io : ∀ a : ring ε.range, IsExp ε a (exp (io a))

  sl : GQ → (K ≃ₐ[Ω] K)
  sl_io : ∀ (g : GQ) (a a' : ring ε.range), (a' : ℍ → ℂ) = cmp g a → sl g (io a) = io a'

  gal : (Ω ≃ₐ[ℚ] Ω) → (K ≃+* K)
  gal_exp : ∀ s f r, (exp (gal s f)).coeff r = s ((exp f).coeff r)

  an : K →+* Mero
  an_io : ∀ a : ring ε.range, an (io a) = germ a
attribute [instance] Frac.fld Frac.alg
end GlobalTheory.FN


