-- Prove2me | Definitions.hex_b1.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPosLowerBoundSections
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPosLowerBoundSections
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T23:29:51.99815+00:00
-- url     : https://prove2.me/theorems/b1d5429e-9ca2-5357-ba31-6f2811e083a6
-- title:
--   Exists Pos Lower Bound Sections
-- statement:
--   Definitions and structural lemmas for Exists Pos Lower Bound Sections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsPosLowerBoundSections.lean

import Mathlib
import Definitions.hex_cb.hex_7a.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveOpen
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_80.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_BigStatementPfB
import Definitions.hex_92.hex_55.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FullTranscendenceDegree
import Definitions.hex_70.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CompSplitAndGenValInj
import Definitions.hex_fb.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NoCommonZeroOfReadings
import Definitions.hex_f3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsCompactOfDefinite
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
namespace GlobalTheory.BignessCompare
open Formalism.L2.Pj NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory.IndefiniteRowSideFullHecke.FullTranscendenceDegree (CuspAt XP Generates ptNorm l2Norm FullTrdeg SmallForm ExistsNonzeroCuspFormOfWeightPair CurveModelAt CurveModelExists
  ptNorm_nonneg)
section Model
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {κ : Type} [Fintype κ]
end Model
section Weights
variable {D : D7} {j : ℕ}
end Weights
section Record
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j)
variable {ι : Type} (Ω : ι → Type) [∀ Z, Field (Ω Z)] [∀ Z, Algebra B.KO (Ω Z)] (gF : ∀ Z, X.Forms →ₐ[B.KO] Ω Z)
  (hinj : ∀ (u : WeightFamilies.Wt D j) (F : B.Cusp j u), (∀ Z, gF Z (X.inc u F) = 0) → F = 0)
end Record
section Inst
variable {D : D7} {T : Formalism.L2.Pj.Top D} (h : LawsP T) (j : ℕ) (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c)
  {ka wL wF : WeightFamilies.Wt D j}
def GenNeZero {u : WeightFamilies.Wt D j} (F : CuspAt h j u) : Prop :=
  ∀ Z : Comp (T.Q.Xo j) T.Q.c, evC hG Z (F.1 : T.R j) ≠ 0
def HasForms (wL : WeightFamilies.Wt D j) : Prop :=
  ∀ Z : Comp (T.Q.Xo j) T.Q.c, ∃ g : CuspAt h j wL, evC hG Z (g.1 : T.R j) ≠ 0
include h hj in

theorem genFromTest : GenFromTest (T.Q.Xo j) T.Q.c hG := fun Z => h.allTest j hj (Om Z) (genFr hG Z)
def Bounds (σ : T.Q.c.F →+* ℂ) {N : ℕ} (w : Fin N → CuspAt h j wL) (k m₀ : ℕ) (β : CuspAt h j (wsmul k wL))
    (C : ℝ) : Prop :=
  ∀ p : FPt (T.U j σ).X, ptNorm h j σ (wsmul k wL) β p ≤ C * l2Norm h j σ w p ^ k ∧
    ptNorm h j σ (wsmul k wL) β p ^ m₀ ≤ C * l2Norm h j σ w p ^ (k * m₀ + 1)
def SmallOne {N : ℕ} (w : Fin N → CuspAt h j wL) : Prop :=
  ∃ (σ : T.Q.c.F →+* ℂ) (k m₀ : ℕ) (β : CuspAt h j (wsmul k wL)) (C : ℝ),
    GoodEmb T.Q.c σ ∧ 1 ≤ m₀ ∧ GenNeZero h j hG β ∧ Bounds h j σ w k m₀ β C
def SmallAll {N : ℕ} (w : Fin N → CuspAt h j wL) : Prop :=
  ∃ (k m₀ : ℕ) (β : CuspAt h j (wsmul k wL)) (C : ℝ),
    1 ≤ m₀ ∧ GenNeZero h j hG β ∧ ∀ σ, GoodEmb T.Q.c σ → Bounds h j σ w k m₀ β C
def IsHyperbolicFrameAt (e : ℕ) (wL wF : WeightFamilies.Wt D j) : Prop :=
  ∃ (w' : WeightFamilies.Wt D j) (θ : CuspAt h j w'), wadd wF w' = wsmul e wL ∧ GenNeZero h j hG θ
def Extra (G : GlobalFamilyData (recPlus h j hj) ka wL wF) : Prop :=
  (j < D.R.m → SmallAll h j hG G.w) ∧ ∃ e ≤ WeightFamilies.dimY D j + 4, IsHyperbolicFrameAt h j hG e wL wF
def CurveOn (b : Bool) : Prop :=
  ∀ (hG : GenFrEx (T.Q.Xo j) T.Q.c) (ka wL wF : WeightFamilies.Wt D j) (G : GlobalFamilyData (recPlus h j hj) ka wL wF)
    (la : HeightOneSpectrum (𝓞 (recB h.toLawsCore).KO)) (S : Scal (recB h.toLawsCore))
    (g₀ : (recB h.toLawsCore).Cusp j wF), (Extra h j hj hG G ↔ b = true) →
    SpanW (recPlus h j hj) G.w S → Formalism.L2.Pj.BigAt h j hj hG G → ThAt h j hj hG G g₀ →
    (recPlus h j hj).NonZeroComp wF g₀ → Nonempty (CurveModel G la g₀)
def SecondAt : Prop :=
  ∀ (hG : GenFrEx (T.Q.Xo j) T.Q.c) (ka wL wF : WeightFamilies.Wt D j) (G : GlobalFamilyData (XP h j hj) ka wL wF)
    (S : Scal (recB h.toLawsCore)), CurveModelAt h j hj hG G S
end Inst
end GlobalTheory.BignessCompare


