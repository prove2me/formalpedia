-- Prove2me | Definitions.hex_88.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Row1
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Row1
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:05:45.641645+00:00
-- url     : https://prove2.me/theorems/88e2538e-36a8-5df2-9559-be5527de26d9
-- title:
--   Row1
-- statement:
--   Definitions and structural lemmas for Row1, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Row1.lean

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
namespace GlobalTheory.CompanionTheory.GJTwo
section D
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
def mx (r : Fin 2 → F) : ℝ := max (modulus (r 0) : ℝ) (modulus (r 1) : ℝ)
def row1 (r₂ : Fin 2 → F) (x y : F) : Fin 2 → F := ![y / r₂ 1 + x * r₂ 0, x * r₂ 1]
def cM (ψ : AddChar F Circle) : Measure ((Fin 2 → F) × F × F) :=
  (LFS.vol2 ψ).prod ((selfDualMeasure ψ).prod (selfDualMeasure ψ))
open Classical in

def Ff (f : GL (Fin 2) F → ℂ) (p : (Fin 2 → F) × F × F) : ℂ :=
  if h : p.2.2 = 0 ∨ p.1 1 = 0 then 0 else
    f (uni2 p.2.1 * dg2 (Units.mk0 p.2.2 (fun e => h (Or.inl e))) 1 * hr p.1) *
      (((modulus p.2.2 : ℝ) ^ (-2 : ℤ) : ℝ) : ℂ)
def zI (W : GL (Fin 2) F → ℂ) (μ : Fˣ →* ℂˣ) (s : ℂ) (g : GL (Fin 2) F) : F → ℂ :=
  onU fun a => W (dg2 a 1 * g) * ((μ a : ℂˣ) : ℂ) * mp a (s - 3 / 2)
end D
end GlobalTheory.CompanionTheory.GJTwo


