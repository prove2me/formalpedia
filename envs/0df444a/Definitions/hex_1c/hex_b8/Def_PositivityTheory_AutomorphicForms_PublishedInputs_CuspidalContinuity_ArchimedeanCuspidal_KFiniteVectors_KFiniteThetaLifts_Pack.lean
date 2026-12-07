-- Prove2me | Definitions.hex_1c.hex_b8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_Pack
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_Pack
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:06:05.712614+00:00
-- url     : https://prove2.me/theorems/1cb87dda-b27b-5a13-9420-a78a3c546f8e
-- title:
--   Pack
-- statement:
--   Definitions and structural lemmas for Pack, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/KFiniteThetaLifts/Pack.lean

import Definitions.hex_15.hex_c4.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_QuadraticBaseChangeGL3Statement
import Definitions.hex_f7.hex_12.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_LocalFunctionalEquationGL3GL2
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
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
namespace Ad3.K.QuadraticBaseChangeGL3
variable {K : Type} [Field K] [NumberField K]
structure Pack (DK : DatK K) (c : HeckeCharacter K) (n : ℤ) (t : ℝ) (S : Finset (PlK K)) (I I' Z Z' : ℂ → ℂ) : Prop where
  dI : Differentiable ℂ I
  dI' : Differentiable ℂ I'
  oI : Ord I (1 / 3)
  oI' : Ord I' (1 / 3)
  fe : ∀ s, I s = I' (1 - s)
  eu : ∀ s : ℂ, 1 < s.re → I s = Z s * eulK DK c S s
  eu' : ∀ s : ℂ, 1 < s.re → I' s = Z' s * eulK DK c⁻¹ S s
  nZ : ∀ s : ℂ, 1 / 4 < s.re → Z s ≠ 0
  nZ' : ∀ s : ℂ, 1 / 4 < s.re → Z' s ≠ 0
  dZ : DifferentiableOn ℂ (fun s => (Z s)⁻¹) {s | 1 / 4 < s.re}
  dZ' : DifferentiableOn ℂ (fun s => (Z' s)⁻¹) {s | 1 / 4 < s.re}
  oZ : Ord (fun s => (Z s)⁻¹) (1 / 3)
  oZ' : Ord (fun s => (Z' s)⁻¹) (1 / 3)
  lfe : ∀ s : ℂ, 1 / 4 < s.re → s.re < 3 / 4 → Z' (1 - s) = gamSK DK c n t S s * Z s
variable (K) in

def Asm : Prop :=
  ∀ (DK : DatK K) c n t S (I I' Z Z' : ℂ → ℂ), Pack DK c n t S I I' Z Z' →
    ∃ Λ Λ', ContK DK c S Λ ∧ ContK DK c⁻¹ S Λ' ∧
      ∀ s : ℂ, 1 / 4 < s.re → s.re < 3 / 4 → Λ s = gamSK DK c n t S s * Λ' (1 - s)
variable (K) in

def Out : Prop :=
  Module.finrank ℚ K = 2 → IsTotallyComplex K → ∀ (D : Dat) (L : GP.Loc D), Explicit D L → ∀ hV : WhA (GP.VA L),
    QOut D (GP.VA L) hV → ∃ DK : DatK K, DK.k = D.k ∧ BCOf D DK ∧
      ∀ c n t S, AdmK DK c n t S → ∃ I I' Z Z', Pack DK c n t S I I' Z Z'
end Ad3.K.QuadraticBaseChangeGL3


