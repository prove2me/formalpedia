-- Prove2me | Definitions.hex_14.hex_a7.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_PrimePairSetSecond
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_PrimePairSetSecond
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T19:19:18.631497+00:00
-- url     : https://prove2.me/theorems/14a7fb3e-5b35-5f76-bd64-f7929053958f
-- title:
--   Prime Pair Set Second
-- statement:
--   Definitions and structural lemmas for Prime Pair Set Second, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/PrimePairSetSecond.lean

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
namespace primeSetTwoBounds
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
variable {ψ : AddChar (Ad E) ℂ}
def cut (j : ℕ) (u : GA E k) : GA E k := u * blkU (r := j) (m := j) fun t => -u.val t.1.1 t.1.2
def sd (n : GA E k) : Ad E := ∑ p : Fin k × Fin k with (p.2 : ℕ) = p.1 + 1, n.val p.1 p.2
end primeSetTwoBounds
end PositivityTheory.AdelicQuotientData
end


