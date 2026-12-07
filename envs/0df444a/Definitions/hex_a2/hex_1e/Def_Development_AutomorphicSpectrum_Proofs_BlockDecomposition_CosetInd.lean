-- Prove2me | Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:30:33.328565+00:00
-- url     : https://prove2.me/theorems/a21eb208-fec8-5871-888d-cadf4ead1e07
-- title:
--   Coset Ind
-- statement:
--   Definitions and structural lemmas for Coset Ind, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CosetInd.lean

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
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
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
namespace GlobalTheory.CompanionTheory.WS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
def rowAct (h : GL (Fin 2) F) (v : F × F) : F × F :=
  (v.1 * h.val 0 0 + v.2 * h.val 1 0, v.1 * h.val 0 1 + v.2 * h.val 1 1)
def IsSB (Ψ : F × F → ℂ) : Prop := IsLocallyConstant Ψ ∧ HasCompactSupport Ψ
def pF (χ : AddChar F Circle) (Φ : F × F → ℂ) (p : F × F) : ℂ :=
  ∫ t, Φ (p.1, t) * (χ (p.2 * t) : ℂ) ∂selfDualMeasure χ
def inn (χ : AddChar F Circle) (Ψ : F × F → ℂ) (u : Fˣ) : ℂ :=
  ∫ y, Ψ ((u : F), (u : F) * y) * (χ (-y) : ℂ) ∂selfDualMeasure χ
def den (χ : AddChar F Circle) (c₁ c₂ : Fˣ →* ℂˣ) (Ψ : F × F → ℂ) (u : Fˣ) : ℂ :=
  ((c₁ u : ℂˣ) : ℂ) * (((c₂ u)⁻¹ : ℂˣ) : ℂ) * mp u 1 * inn χ Ψ u
def lin (χ : AddChar F Circle) (c₁ c₂ : Fˣ →* ℂˣ) (Ψ : F × F → ℂ) : ℂ :=
  ∫ u : Fˣ, den χ c₁ c₂ Ψ u ∂multHaar F
def WL (χ : AddChar F Circle) (c₁ c₂ : Fˣ →* ℂˣ) (Ψ : F × F → ℂ) (g : GL (Fin 2) F) : ℂ :=
  ((c₁ (Matrix.GeneralLinearGroup.det g) : ℂˣ) : ℂ) * mp (Matrix.GeneralLinearGroup.det g) (1 / 2) *
    lin χ c₁ c₂ (Ψ ∘ rowAct g)
variable (F) in

def Ln (n : ℤ) : Set (F × F) := {v | v.1 ∈ valBall F n ∧ v.2 ∈ valBall F n}
def cosetInd (n : ℤ) (x : F × F) : F × F → ℂ := Set.indicator {v | v - x ∈ Ln F n} 1
def spanSet (n : ℤ) (x : F × F) : Set (F × F) := {v | ∃ a ∈ 𝒪[F], v - (a • x) ∈ Ln F n}
variable (F) in

def lat0 : F × F → ℂ := Set.indicator (Ln F 0) 1
end GlobalTheory.CompanionTheory.WS


