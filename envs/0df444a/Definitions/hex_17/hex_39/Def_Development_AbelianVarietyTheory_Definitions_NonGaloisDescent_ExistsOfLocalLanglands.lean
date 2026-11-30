-- Prove2me | Definitions.hex_17.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLocalLanglands
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLocalLanglands
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T20:23:54.185235+00:00
-- url     : https://prove2.me/theorems/1739e729-268c-525d-8027-a7f73a9003ed
-- title:
--   Exists Of Local Langlands
-- statement:
--   Definitions and structural lemmas for Exists Of Local Langlands, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsOfLocalLanglands.lean

import Mathlib
import Definitions.hex_0a.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_EpsMeasFamily
import Definitions.hex_f0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussSumNeZeroOfRamified
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_3d.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormVZpowDegEq
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.LocLanglands.MeasModel
section Tate
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {ψ : AddChar k Circle} {χ : kˣ →* ℂˣ}
open Classical in

def condAbs (ψ : AddChar k Circle) : ℝ := if h : ∃ c, HasConductor ψ c then nabs k h.choose else 1
end Tate
variable {Ω : Type} [Field Ω] {A : ValuationSubring Ω}
section
variable {K L : Type} [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω]
  [Field L] [NumberField L] [Algebra L Ω] [IsAlgClosure L Ω]
  {v : HeightOneSpectrum (𝓞 K)} {v' : HeightOneSpectrum (𝓞 L)} {h : IsPlaceOver A v} {h' : IsPlaceOver A v'}
variable [Algebra K L]
end
def measOf (ε : EpsFamily A) : EpsMeasFamily A := fun L _ _ _ _ v h ψ t x =>
  WD.unitOf ((t * Real.sqrt (condAbs ψ) : ℝ) : ℂ) ^ x.lpDim * ε L v h ψ (x.lpTw (-(1 / 2)))
def centreOf (ε : EpsMeasFamily A) : EpsFamily A := fun L _ _ _ _ v h ψ x =>
  ε L v h ψ (Real.sqrt (condAbs ψ))⁻¹ (x.lpTw (1 / 2))
end GlobalTheory.LocLanglands.MeasModel
end


