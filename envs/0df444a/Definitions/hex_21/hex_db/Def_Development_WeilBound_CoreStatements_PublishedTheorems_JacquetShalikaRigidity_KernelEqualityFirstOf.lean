-- Prove2me | Definitions.hex_21.hex_db.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_KernelEqualityFirstOf
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_KernelEqualityFirstOf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T19:18:09.662015+00:00
-- url     : https://prove2.me/theorems/21dbbbb3-d2b7-58bd-a41b-747c3de2ebed
-- title:
--   Kernel Equality First Of
-- statement:
--   Definitions and structural lemmas for Kernel Equality First Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/KernelEqualityFirstOf.lean

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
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
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.AdelicQuotientData
namespace PKEq1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
def fC (η : (Fin k → Ad E) → ℝ) (s : (Fin k → Ad E) → GA E k) (φ : XB E k) (g : GA E k) : ℂ :=
  (η (lastRow g) : ℂ) * φ (g * (s (lastRow g))⁻¹)
open scoped ValuativeRel
section Loc
variable {w : Pl E}
end Loc
section Loc2
variable {w : Pl E}
end Loc2
open scoped ValuativeRel
end PKEq1
end PositivityTheory.AdelicQuotientData
end


