-- Prove2me | Definitions.hex_6a.hex_8d.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_EuclideanHeightMul
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_EuclideanHeightMul
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T19:49:37.951324+00:00
-- url     : https://prove2.me/theorems/6a8d2970-4db1-554f-b149-dde39bc98998
-- title:
--   Euclidean Height Mul
-- statement:
--   Definitions and structural lemmas for Euclidean Height Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/EuclideanHeightMul.lean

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
namespace EuclideanHeightMul
open GroundTheory.Automorphic
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
def Vn (m : ℝ) : Set (GA E k) :=
  {c | (∀ w : InfinitePlace E, ∀ i j,
      ‖((Reduction.infAt w c : Matrix (Fin k) (Fin k) w.Completion) - 1) i j‖ < m) ∧
    ∀ v, v ∉ (∅ : Finset (HeightOneSpectrum (𝓞 E))) →
      Reduction.finAt v c ∈ GLnLocal.integralGL (v.adicCompletion E) k}
end EuclideanHeightMul
namespace EuclideanHeightMul
open GroundTheory.Automorphic
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
end EuclideanHeightMul
end PositivityTheory.AdelicQuotientData
end


