-- Prove2me | Definitions.hex_0d.hex_bf.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_WeightCoefficients
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_WeightCoefficients
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T19:47:19.290853+00:00
-- url     : https://prove2.me/theorems/0dbfbd78-3dda-543d-9e6c-331c12ff1402
-- title:
--   Weight Coefficients
-- statement:
--   Definitions and structural lemmas for Weight Coefficients, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/WeightCoefficients.lean

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.AdelicQuotientData
namespace WeightCoefficients
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
def HS (m : ℕ) : Set (GA E k) := {h | ∃ γ u, IsMir m γ ∧ UU (m + 1) u ∧ h = ratGL E k γ * u}
def rhoB (m : ℕ) : Measure (GA E k) :=
  Measure.map (fun x : UnipotentBlockColumnIndex k m m → Ad E => (blkU x : GA E k))
    ((vecMeasure E (UnipotentBlockColumnIndex k m m)).restrict (vecDomain E (UnipotentBlockColumnIndex k m m)))
def rhoA (m : ℕ) : Measure (GA E k) := Measure.sum fun ξ : RowT E k m => Measure.dirac (ratGL E k (gam ξ))
def bA (m : ℕ) (β : GA E k → ℝ≥0∞) (g : GA E k) : ℝ≥0∞ := ∑' ξ : RowT E k m, β ((ratGL E k (gam ξ))⁻¹ * g)
variable {ψ : AddChar (Ad E) ℂ}
end WeightCoefficients
end PositivityTheory.AdelicQuotientData
end


