-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.ExponentialDecomposition.corner_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:00:08.179475+00:00
-- url     : https://prove2.me/submissions/967e0848-b07e-4e41-84e1-1d69c614f2ca

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_27.hex_21.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ExponentialDecomposition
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
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.ExponentialDecomposition
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
namespace PositivityTheory.AdelicQuotientData.ExponentialDecomposition
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (s : R →ₙ+* S) (g : GL (Fin k) R) (i c : Fin k)
    (h : g.val i c = (1 : Matrix (Fin k) (Fin k) R) i c) :
    (cornerGL k s g).val i c = (1 : Matrix (Fin k) (Fin k) S) i c := by
  change (1 : Matrix (Fin k) (Fin k) S) i c - s ((1 : Matrix (Fin k) (Fin k) R) i c) + s (g.val i c) = _
  rw [h, sub_add_cancel]
end PositivityTheory.AdelicQuotientData.ExponentialDecomposition
