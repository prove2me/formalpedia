-- Prove2me | solution 1 for GlobalTheory.BignessCompare.nonZeroComp_iff_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:30:23.294428+00:00
-- url     : https://prove2.me/submissions/d2f5bd81-0587-409f-9f82-2319eecdf7cc

import Mathlib
import Definitions.hex_cb.hex_7a.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveOpen
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_80.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_BigStatementPfB
import Definitions.hex_92.hex_55.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FullTranscendenceDegree
import Definitions.hex_70.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CompSplitAndGenValInj
import Definitions.hex_fb.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NoCommonZeroOfReadings
import Definitions.hex_f3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsCompactOfDefinite
import Definitions.hex_b1.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPosLowerBoundSections
import Theorems.hex_08.hex_c7.Thm_Formalism_L2_Pj_ptNorm_nonneg
import Theorems.hex_e7.hex_7a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FullTranscendenceDegree_ptNorm_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BignessCompare
open Formalism.L2.Pj NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory.IndefiniteRowSideFullHecke.FullTranscendenceDegree (CuspAt XP Generates ptNorm l2Norm FullTrdeg SmallForm ExistsNonzeroCuspFormOfWeightPair CurveModelAt CurveModelExists
  ptNorm_nonneg)
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j)
variable {ι : Type} (Ω : ι → Type) [∀ Z, Field (Ω Z)] [∀ Z, Algebra B.KO (Ω Z)] (gF : ∀ Z, X.Forms →ₐ[B.KO] Ω Z)
  (hinj : ∀ (u : WeightFamilies.Wt D j) (F : B.Cusp j u), (∀ Z, gF Z (X.inc u F) = 0) → F = 0)
include hinj
namespace GlobalTheory.BignessCompare
theorem _root_.solution {wL : WeightFamilies.Wt D j}
    (hs : ∀ Z, ∃ g : B.Cusp j wL, gF Z (X.inc wL g) ≠ 0 ∧ ∀ Z', Z' ≠ Z → gF Z' (X.inc wL g) = 0)
    {u : WeightFamilies.Wt D j} (F : B.Cusp j u) : X.NonZeroComp u F ↔ ∀ Z, gF Z (X.inc u F) ≠ 0 := by
  refine ⟨fun hF Z h0 => ?_, fun hF w' G hG => hinj w' G fun Z => ?_⟩
  · obtain ⟨g, h1, h2⟩ := hs Z
    obtain ⟨H, hH⟩ := X.inc_mul u wL F g
    have hz : H = 0 := by
      refine hinj _ H fun Z' => ?_
      rw [← hH, map_mul]
      by_cases e : Z' = Z
      · subst e
        rw [h0, zero_mul]
      · rw [h2 Z' e, mul_zero]
    have hg0 : g = 0 := hF wL g (by rw [hH, hz, map_zero])
    exact h1 (by rw [hg0, map_zero, map_zero])
  · have := congrArg (gF Z) hG
    rw [map_mul, map_zero] at this
    exact (mul_eq_zero.1 this).resolve_left (hF Z)
end GlobalTheory.BignessCompare
