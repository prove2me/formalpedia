-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.CornerEmbeddingGL.corner_embM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:03:08.543288+00:00
-- url     : https://prove2.me/submissions/fca90eec-7415-40dc-8b07-e7bb9d2b259e

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_8a.hex_e5.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_CornerEmbeddingGL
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
open PositivityTheory.AdelicQuotientData.CornerEmbeddingGL
variable {R : Type} [CommRing R] {k m : ℕ}
variable {ι : GL (Fin k) R →* GL (Fin m) R}
namespace PositivityTheory.AdelicQuotientData.CornerEmbeddingGL
theorem _root_.solution {S : Type} [CommRing S] (s : R →ₙ+* S) (A : Matrix (Fin k) (Fin k) R) :
    (1 - matN m s 1 + matN m s (embM m A) : Matrix (Fin m) (Fin m) S) = embM m (1 - matN k s 1 + matN k s A) := by
  ext i c
  rw [embM_apply (m := m) (1 - matN k s 1 + matN k s A)]
  change (1 : Matrix (Fin m) (Fin m) S) i c - s ((1 : Matrix (Fin m) (Fin m) R) i c) + s (embM m A i c) = _
  rw [embM_apply]
  split_ifs with h
  · change _ = (1 : Matrix (Fin k) (Fin k) S) ⟨i, h.1⟩ ⟨c, h.2⟩ - s ((1 : Matrix (Fin k) (Fin k) R) ⟨i, h.1⟩ ⟨c, h.2⟩) + s (A ⟨i, h.1⟩ ⟨c, h.2⟩)
    rw [one_corner i c h, one_corner i c h]
  · exact sub_add_cancel _ _
end PositivityTheory.AdelicQuotientData.CornerEmbeddingGL
