-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.UnipotentMeasureProperties.fx_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:47:04.087191+00:00
-- url     : https://prove2.me/submissions/39d70cab-2792-4789-8734-4602bd9a10f0

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_49.hex_9b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_UnipotentMeasureProperties
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.UnipotentMeasureProperties
variable {R : Type} [CommRing R] {k : ℕ}
namespace PositivityTheory.AdelicQuotientData.UnipotentMeasureProperties
theorem _root_.solution {P Q : Fin k → Prop} {γ γ' : GL (Fin k) R} (h : Fx P Q γ) (h' : Fx P Q γ') :
    Fx P Q (γ * γ') := by
  intro i c hic
  rw [Units.val_mul, Matrix.mul_apply]
  rcases hic with hi | hc
  · have e : ∀ l, γ.val i l = (1 : Matrix (Fin k) (Fin k) R) i l := fun l => h i l (Or.inl hi)
    simp_rw [e]
    rw [← Matrix.mul_apply, Matrix.one_mul]
    exact h' i c (Or.inl hi)
  · have e : ∀ l, γ'.val l c = (1 : Matrix (Fin k) (Fin k) R) l c := fun l => h' l c (Or.inr hc)
    simp_rw [e]
    rw [← Matrix.mul_apply, Matrix.mul_one]
    exact h i c (Or.inr hc)
end PositivityTheory.AdelicQuotientData.UnipotentMeasureProperties
