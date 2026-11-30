-- Prove2me | Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T04:54:32.256606+00:00
-- url     : https://prove2.me/theorems/e650d9b2-f85a-5715-be06-4dbd0f08368e
-- title:
--   Good Chi
-- statement:
--   Definitions and structural lemmas for Good Chi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GoodChi.lean

import Mathlib
import Definitions.hex_5a.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NStageTrivialCharacterCoeffEq
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.MemN
open Formalism.BasicNotions GlobalTheory.Mem NumberField IsDedekindDomain
def ShaOK (B : Pre) (s : ℕ → ℕ → ℚ) : Prop :=
  ∃ ldat : ∀ (p : ℕ) [Fact p.Prime], Formalism.GaloisCohomology.LData B.host.E (AlgebraicClosure B.host.E) p,
    ∀ (p : ℕ) [Fact p.Prime] (e : ℕ), 0 < e → e < B.R.t → ∀ n : ℕ,
      Formalism.GaloisCohomology.shaLen (ldat p) (e : ℤ) = (n : ℕ∞) → s p e = (n : ℚ)
abbrev Chi (B : Pre) : Type := ∀ k : Fin 2, Fin B.R.f → Fin B.R.m → (ZMod (B.host.g k))ˣ
def GoodChi (B : Pre) (χ : Chi B) : Prop :=
  ∃ f : ∀ k : Fin 2, Fin B.R.f → Polynomial (ZMod (B.host.g k)), ∀ k,
    haveI : Fact (B.host.g k).Prime := ⟨B.host.g_prime k⟩
    Formalism.CyclotomicNorms.IsGood B.R.r (B.host.g k) (f k) (χ k) ∧
      Formalism.CyclotomicNorms.IsGood B.R.r (B.host.g k) (f k) (fun v j => (χ k v j)⁻¹)
def HasChi {B : Base} {C : Cols B} {W : RowsRest B C} (nd : NData B.R B.host W.what₂) (χ : Chi B.toPre) : Prop :=
  ∃ e : ∀ k, nd.PlG k ≃ Fin B.R.f, ∀ k v, nd.chiT k v = χ k (e k v)
structure IsSer (r g N : ℕ) (e : Polynomial (ZMod g) → MonoidAlgebra ℂ (GL (Fin r) (ZMod g))) : Prop where
  idem : ∀ f, e f * e f = e f
  central : ∀ f a, e f * a = a * e f
  orth : ∀ f f', f ≠ f' → e f * e f' = 0
  zero : ∀ f, e f = 0 ↔ ¬ (f.Monic ∧ f.natDegree = r ∧ f.coeff 0 ≠ 0)
  sum : ∃ S : Finset (Polynomial (ZMod g)),
    (∀ f, f ∈ S ↔ f.Monic ∧ f.natDegree = r ∧ f.coeff 0 ≠ 0) ∧ ∑ f ∈ S, e f = 1
  rat : ∀ f x, (e f).coeff x ∈
    IntermediateField.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / (N : ℕ))}
end GlobalTheory.MemN


