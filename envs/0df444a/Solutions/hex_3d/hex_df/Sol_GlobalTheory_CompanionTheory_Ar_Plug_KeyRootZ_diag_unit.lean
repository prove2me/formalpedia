-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Plug.KeyRootZ.diag_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:12:14.257112+00:00
-- url     : https://prove2.me/submissions/10f01528-b75d-42b3-8244-a7eb79d256cb

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_3c.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginRootIndexBound
import Definitions.hex_ba.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TriangularSpanCoeffRatio
import Definitions.hex_85.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagEqualChangeLowerTriangular
import Definitions.hex_fb.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianMapLieModelLatticeStatement
import Definitions.hex_1b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameNormsContinuousAlongEmbeddingFamilies
import Definitions.hex_9e.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalFractionField
import Definitions.hex_26.hex_ef.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsLocalChartCentre
import Definitions.hex_09.hex_e2.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_SubringSpecMorphismExt
import Definitions.hex_4f.hex_a0.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_LieLatticeLocalRing
import Definitions.hex_a4.hex_ef.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_LieModelLocalSubringAction
import Definitions.hex_b2.hex_48.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_EigenLatticeDecomposition
import Definitions.hex_3d.hex_3f.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_LieLatticeActionStable
import Definitions.hex_7b.hex_e4.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ConstantRegularAwayFibres
import Definitions.hex_38.hex_8b.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_GenericFrameRootOrigin
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_9a.hex_0a.Thm_GlobalTheory_CompanionTheory_Ar_Rec_FinRd_Roots_diag_compare_of_triIn
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
open AlgebraicGeometry CategoryTheory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.KeyRootZ
namespace GlobalTheory.CompanionTheory.Ar.Plug.KeyRootZ
theorem _root_.solution {Ω Li : Type} [Field Ω] [AddCommGroup Li] [Module Ω Li] (A : Subring Ω) {n : ℕ} (u w b : Fin n → Li)
    (dd tt : Fin n → Ω) (hu : LinearIndependent Ω u) (hw : FinRd.Roots.TriIn u dd w) (hb : FinRd.Roots.TriIn u tt b)
    (hd : ∀ i, dd i ≠ 0) (ht : ∀ i, tt i ≠ 0)
    (hs : Submodule.span A (Set.range w) = Submodule.span A (Set.range b)) (i : Fin n) :
    ∃ c ∈ A, ∃ c' ∈ A, dd i = c * tt i ∧ tt i = c' * dd i := by
  obtain ⟨c, hc⟩ := FinRd.Roots.diag_compare_of_triIn A Ω Li n u w b dd tt 1 hu hw hb ht
    (fun x hx => by rw [one_smul, ← hs]; exact hx) i
  obtain ⟨c', hc'⟩ := FinRd.Roots.diag_compare_of_triIn A Ω Li n u b w tt dd 1 hu hb hw hd
    (fun x hx => by rw [one_smul, hs]; exact hx) i
  refine ⟨c, c.2, c', c'.2, ?_, ?_⟩
  · have e := hc
    rw [map_one, one_mul] at e
    exact e
  · have e := hc'
    rw [map_one, one_mul] at e
    exact e
end GlobalTheory.CompanionTheory.Ar.Plug.KeyRootZ
