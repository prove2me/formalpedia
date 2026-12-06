-- Prove2me | Definitions.hex_45.hex_c8.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_MeasureInverseInduction
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_MeasureInverseInduction
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T19:19:36.433157+00:00
-- url     : https://prove2.me/theorems/45c8e247-2306-565e-bad8-b877069b18dd
-- title:
--   Measure Inverse Induction
-- statement:
--   Definitions and structural lemmas for Measure Inverse Induction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/MeasureInverseInduction.lean

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_UpqTopology_left_inv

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
namespace MeasureInverseInduction
set_option synthInstance.maxHeartbeats 400000
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
def invE (Γ : Set (GL (Fin k) E)) (hΓ : ∀ γ ∈ Γ, γ⁻¹ ∈ Γ) : Γ ≃ Γ where
  toFun γ := ⟨γ.1⁻¹, hΓ _ γ.2⟩
  invFun γ := ⟨γ.1⁻¹, hΓ _ γ.2⟩
  left_inv γ := Subtype.ext (inv_inv γ.1)
  right_inv γ := Subtype.ext (inv_inv γ.1)
variable [IsTotallyComplex E]
end MeasureInverseInduction
end PositivityTheory.AdelicQuotientData
end


