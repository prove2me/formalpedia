-- Prove2me | solution 1 for BookProof.QgOuterFockInteractionFL.QgFamily.outerHam_esa
-- status  : ACCEPTED   (prove)
-- author  : @Ethan Cheung Wang
-- created : 2026-10-22T05:33:14.603999+00:00
-- url     : https://prove2.me/submissions/04ae7951-4893-4917-8a22-63540ebfa600

import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_15.hex_b3.Def_ChapterQgOuterFockFullFL
import Definitions.hex_81.hex_f7.Def_ChapterQg3DGaugeEsa
import Definitions.hex_58.hex_53.Def_ChapterQuantumGravity3DGauge
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_92.hex_6c.Def_ChapterSqSumFarisLavine
import Mathlib
import Theorems.hex_8a.hex_a5.Thm_BookProof_QgOuterFockCoreFL_CoreData_gcSeq_tendsto
import Theorems.hex_f8.hex_04.Thm_BookProof_QgOuterFockCoreFL_CoreData_gcSeq_ext_tendsto
import Theorems.hex_ee.hex_5b.Thm_BookProof_QgOuterFockCoreFL_CoreData_gcSeq_mem
import Theorems.hex_5d.hex_10.Thm_BookProof_QgOuterFockCoreFL_CoreData_ext_core
import Theorems.hex_9f.hex_5e.Thm_BookProof_QgOuterFockCoreFL_CoreData_ext_essentiallySelfAdjointOn
import Theorems.hex_d0.hex_9d.Thm_BookProof_QgOuterFockInteractionFL_QgFamily_secHam_symmetricOn
import Theorems.hex_19.hex_ff.Thm_BookProof_QgOuterFockInteractionFL_QgFamily_flc_nonneg
import Theorems.hex_e9.hex_5a.Thm_BookProof_QgOuterFockInteractionFL_QgFamily_secData_commForm_le
import Theorems.hex_87.hex_74.Thm_BookProof_DirectSumEsa_dsOp_essentiallySelfAdjointOn

import Definitions.hex_06.hex_6a.Def_ChapterQgOuterFockInteractionFL
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
open BookProof.HermiteProductCore
open BookProof.QgOuterFock
open BookProof.QgOuterFockInteractionFL
open BookProof.QgOuterFockInteractionFL.QgFamily



open Finset MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.QgHermiteOscillator BookProof.FarisLavine
open BookProof.DirectSumEsa
open BookProof.QgOuterFock BookProof.QgOuterFockFL BookProof.QgOuterFockCoreFL
open BookProof.QgOuterFockFullFL
open BookProof.Qg3DGaugeEsa BookProof.QuantumGravity3DGauge
open BookProof.GaussCoreQuadBounds BookProof.SqSumFarisLavine

noncomputable section

variable (F : QgFamily)

open Filter Topology in
theorem qiOuter_core_defic {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (d : CoreData G) (z : ℂ)
    (h : DeficiencyTrivialAt d.C.dom d.ext z) : DeficiencyTrivialAt d.C₀ d.H₀ z := by
  intro w hw
  apply h w
  intro x
  have hk : ∀ k : ℕ, (inner ℂ (d.ext (d.gcSeq x k)) w : ℂ)
      = z * inner ℂ ((d.gcSeq x k : d.C.dom) : G) w := by
    intro k
    have hc := BookProof.QgOuterFockCoreFL.CoreData.ext_core d
      ⟨((d.gcSeq x k : d.C.dom) : G), BookProof.QgOuterFockCoreFL.CoreData.gcSeq_mem d x k⟩
    have he : (⟨((d.gcSeq x k : d.C.dom) : G), d.gc.le
        (BookProof.QgOuterFockCoreFL.CoreData.gcSeq_mem d x k)⟩ : d.C.dom) = d.gcSeq x k :=
      Subtype.ext rfl
    rw [he] at hc
    rw [hc]
    exact hw _
  have t1 : Tendsto (fun k => (inner ℂ (d.ext (d.gcSeq x k)) w : ℂ)) atTop
      (𝓝 (inner ℂ (d.ext x) w)) :=
    (BookProof.QgOuterFockCoreFL.CoreData.gcSeq_ext_tendsto d x).inner tendsto_const_nhds
  have t2 : Tendsto (fun k => z * (inner ℂ ((d.gcSeq x k : d.C.dom) : G) w : ℂ)) atTop
      (𝓝 (z * inner ℂ (x : G) w)) :=
    ((BookProof.QgOuterFockCoreFL.CoreData.gcSeq_tendsto d x).inner tendsto_const_nhds).const_mul z
  simp only [hk] at t1
  exact tendsto_nhds_unique t1 t2

theorem solution (F : QgFamily) : EssentiallySelfAdjointOn qgOuterCore F.outerHam := by
  refine BookProof.DirectSumEsa.dsOp_essentiallySelfAdjointOn (fun n : ℕ => F.secHam n) ?_
  intro n
  have E := BookProof.QgOuterFockCoreFL.CoreData.ext_essentiallySelfAdjointOn (F.secData n)
    (F.secHam_symmetricOn n) F.flc_nonneg (F.secData_commForm_le n)
  exact ⟨qiOuter_core_defic (F.secData n) _ E.1, qiOuter_core_defic (F.secData n) _ E.2⟩
