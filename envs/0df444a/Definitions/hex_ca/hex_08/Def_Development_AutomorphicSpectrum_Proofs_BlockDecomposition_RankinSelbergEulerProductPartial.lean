-- Prove2me | Definitions.hex_ca.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergEulerProductPartial
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergEulerProductPartial
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:28.921749+00:00
-- url     : https://prove2.me/theorems/ca08d065-c1c0-57c4-b02d-4c63ad7592b1
-- title:
--   Rankin Selberg Euler Product Partial
-- statement:
--   Definitions and structural lemmas for Rankin Selberg Euler Product Partial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergEulerProductPartial.lean

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RankinSelbergEulerProduct
section Loc
variable {N : ℕ} {ω : HeckeCharacter ℚ} {W : G2 → ℂ} {μ₁ μ₂ : ∀ v : Pl, (Qv v)ˣ →* ℂˣ}
  {φ₀ : ∀ v : Pl, (Fin 2 → Qv v) → ℂ}
end Loc
def Aloc (μ₁ μ₂ : ∀ v : Pl, (Qv v)ˣ →* ℂˣ) (φ₀ : ∀ v : Pl, (Fin 2 → Qv v) → ℂ) (c : HeckeCharacter ℚ) (s : ℂ)
    (S : Finset Pl) (x : ∀ v : S, Qv v.1) (κ : G2) (v : S) (a : (Qv v.1)ˣ) : ℂ :=
  W2 (localAdelicChar ℚ v.1) (μ₁ v.1) (μ₂ v.1) (φ₀ v.1) (dg2 a 1 * finAt v.1 κ) *
    conj (W2 (localAdelicChar ℚ v.1) (μ₁ v.1) (μ₂ v.1) (φ₀ v.1) (dg2 a 1 * finAt v.1 κ * uni2 (x v))) *
    ((localChar c v.1 a : ℂˣ) : ℂ) * mp a (s - 1)
def Gloc (μ₁ μ₂ : ∀ v : Pl, (Qv v)ˣ →* ℂˣ) (c : HeckeCharacter ℚ) (s : ℂ) (v : Pl) (a : (Qv v)ˣ) : ℂ :=
  W2 (localAdelicChar ℚ v) (μ₁ v) (μ₂ v) ind0 (dg2 a 1) *
    conj (W2 (localAdelicChar ℚ v) (μ₁ v) (μ₂ v) ind0 (dg2 a 1)) *
    ((localChar c v a : ℂˣ) : ℂ) * mp a (s - 1)
section Glob
variable {N : ℕ} {ω : HeckeCharacter ℚ} {W : G2 → ℂ} {μ₁ μ₂ : ∀ v : Pl, (Qv v)ˣ →* ℂˣ}
  {φ₀ : ∀ v : Pl, (Fin 2 → Qv v) → ℂ}
end Glob
section Unit
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
end Unit
section Core
variable {N : ℕ} {ω : HeckeCharacter ℚ} {W : G2 → ℂ} {μ₁ μ₂ : ∀ v : Pl, (Qv v)ˣ →* ℂˣ}
  {φ₀ : ∀ v : Pl, (Fin 2 → Qv v) → ℂ}
end Core
end GlobalTheory.CompanionTheory.RankinSelbergEulerProduct
end


