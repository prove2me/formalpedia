-- Prove2me | solution 1 for OAI.TriangularHilbert.gridLift_eq
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T03:47:51.698664+00:00
-- url     : https://prove2.me/submissions/067fece6-1e5b-4f4d-aa7b-c85fd1659c85

import Mathlib
import Definitions.hex_7e.hex_52.Def_TriangularHilbert
import Definitions.hex_a9.hex_bb.Def_OAI_Analysis_TriangularHilbert_Gaussian
import Definitions.hex_3c.hex_48.Def_OAI_Analysis_TriangularHilbert_MeshMass
import Definitions.hex_d6.hex_ef.Def_OAI_Analysis_TriangularHilbert_GaussianMoments
import Definitions.hex_36.hex_9d.Def_OAI_Analysis_TriangularHilbert_SignedWindowScalar
import Definitions.hex_4d.hex_c5.Def_OAI_Analysis_TriangularHilbert_MatrixSupport
import Definitions.hex_11.hex_d8.Def_OAI_Analysis_TriangularHilbert_Support
import Definitions.hex_91.hex_b7.Def_OAI_Analysis_TriangularHilbert_WeightedGram
import Definitions.hex_ee.hex_c8.Def_OAI_Analysis_TriangularHilbert_WeightedStar
import Definitions.hex_0e.hex_86.Def_OAI_Analysis_TriangularHilbert_GroupedGaussian
import Definitions.hex_e8.hex_ac.Def_OAI_Analysis_TriangularHilbert_HeatStar
import Definitions.hex_fc.hex_f4.Def_OAI_Analysis_TriangularHilbert_HeatCost
import Definitions.hex_50.hex_0a.Def_OAI_Analysis_TriangularHilbert_NormBounds
import Definitions.hex_fa.hex_50.Def_OAI_Analysis_TriangularHilbert_HeatInsert
import Definitions.hex_fc.hex_fc.Def_OAI_Analysis_TriangularHilbert_GaussianDom
import Definitions.hex_ab.hex_d4.Def_OAI_Analysis_TriangularHilbert_PlaneChart
import Definitions.hex_8d.hex_19.Def_OAI_Analysis_TriangularHilbert_PlaneDom
import Definitions.hex_a0.hex_04.Def_OAI_Analysis_TriangularHilbert_HeatBound
import Definitions.hex_19.hex_7b.Def_OAI_Analysis_TriangularHilbert_GramDeriv
import Definitions.hex_c4.hex_6a.Def_OAI_Analysis_TriangularHilbert_PlaneIntegral
import Definitions.hex_51.hex_1c.Def_OAI_Analysis_TriangularHilbert_PlaneDissipation
import Definitions.hex_6f.hex_e3.Def_OAI_Analysis_TriangularHilbert_SignedTraceOrder
import Definitions.hex_6b.hex_83.Def_OAI_Analysis_TriangularHilbert_MassPlane
import Definitions.hex_22.hex_0b.Def_OAI_Analysis_TriangularHilbert_SignedConvolution
import Definitions.hex_04.hex_e1.Def_OAI_Analysis_TriangularHilbert_RankJump
import Definitions.hex_47.hex_92.Def_OAI_Analysis_TriangularHilbert_ZeroStar
import Definitions.hex_dc.hex_55.Def_OAI_Analysis_TriangularHilbert_StarJump
import Definitions.hex_bc.hex_d8.Def_OAI_Analysis_TriangularHilbert_InitialAlgebra
import Definitions.hex_c2.hex_82.Def_OAI_Analysis_TriangularHilbert_InitialPlane
import Definitions.hex_aa.hex_58.Def_OAI_Analysis_TriangularHilbert_TotalJump
import Definitions.hex_e1.hex_8b.Def_OAI_Analysis_TriangularHilbert_IntWeak
import Definitions.hex_00.hex_b5.Def_OAI_Analysis_TriangularHilbert_StrongLayer
import Definitions.hex_09.hex_81.Def_OAI_Analysis_TriangularHilbert_IntMax
import Definitions.hex_0d.hex_95.Def_OAI_Analysis_TriangularHilbert_FiniteLineMax
import Definitions.hex_6f.hex_9b.Def_OAI_Analysis_TriangularHilbert_MeshJump
import Definitions.hex_4c.hex_06.Def_OAI_Analysis_TriangularHilbert_JumpScalar
import Definitions.hex_b2.hex_2b.Def_OAI_Analysis_TriangularHilbert_Switch
import Definitions.hex_52.hex_db.Def_OAI_Analysis_TriangularHilbert_MaskedDissipation
import Definitions.hex_9d.hex_0a.Def_OAI_Analysis_TriangularHilbert_SortedWindows
import Definitions.hex_dc.hex_ea.Def_OAI_Analysis_TriangularHilbert_MaskedActual
import Definitions.hex_24.hex_2c.Def_OAI_Analysis_TriangularHilbert_SignedCenter
import Definitions.hex_1f.hex_62.Def_OAI_Analysis_TriangularHilbert_SelectedScale
import Definitions.hex_67.hex_16.Def_OAI_Analysis_TriangularHilbert_DiscretePairing
import Definitions.hex_8a.hex_c7.Def_OAI_Analysis_TriangularHilbert_SmoothFormula
import Definitions.hex_90.hex_56.Def_OAI_Analysis_TriangularHilbert_ErrorEnvelope
import Definitions.hex_de.hex_b0.Def_OAI_Analysis_TriangularHilbert_ErrorPairing
import Definitions.hex_64.hex_5b.Def_OAI_Analysis_TriangularHilbert_HardPairing
import Definitions.hex_46.hex_64.Def_OAI_Analysis_TriangularHilbert_GridCell

open OAI OAI.TriangularHilbert
universe uE uF
open MeasureTheory
open scoped BigOperators


theorem solution {D : Finset ℤ} {h : ℝ} (hh : 0 < h) {E : Type uE} [AddCommMonoid E]
    (f : D → D → E) (z : ℝ×ℝ) : gridLift D h f z =
      if hi : gridIndex h z.1 ∈ D then if hj : gridIndex h z.2 ∈ D then
        f ⟨gridIndex h z.1,hi⟩ ⟨gridIndex h z.2,hj⟩ else 0 else 0 := by
  have key : ∀ (i : ℤ) (x : ℝ), x ∈ gridCell h i ↔ gridIndex h x = i := by
    intro i x
    rw [gridCell, gridIndex, Set.mem_Ico, Int.floor_eq_iff, le_div_iff₀ hh, div_lt_iff₀ hh]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> push_cast at * <;> linarith
  unfold gridLift
  simp only [Set.indicator, gridRect, Set.mem_prod, key]
  split_ifs with hi hj
  · rw [Finset.sum_eq_single ⟨_, hi⟩, Finset.sum_eq_single ⟨_, hj⟩]
    · simp
    · intro b _ hb; rw [if_neg]; rintro ⟨-, h2⟩; exact hb (Subtype.ext h2.symm)
    · simp
    · intro b _ hb; refine Finset.sum_eq_zero fun c _ => ?_
      rw [if_neg]; rintro ⟨h1, -⟩; exact hb (Subtype.ext h1.symm)
    · simp
  · refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
    rw [if_neg]; rintro ⟨-, h2⟩; exact hj (h2 ▸ c.2)
  · refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
    rw [if_neg]; rintro ⟨h1, -⟩; exact hi (h1 ▸ b.2)

