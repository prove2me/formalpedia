-- Prove2me | solution 1 for GlobalTheory.FlagEmb.LChart.diag_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:34:27.52067+00:00
-- url     : https://prove2.me/submissions/25b826b8-0dbf-4541-9999-04f6d19befb4

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_c6.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartGluingStatement
import Definitions.hex_1b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartCompatibleStatement
import Definitions.hex_e2.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerVectorBlockTriangularFrameChange
import Definitions.hex_24.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesAgreeOnLieEmbeddingChartStatement
import Definitions.hex_e9.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartSection
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_25.hex_00.Thm_GlobalTheory_IsSaturatedSubmodule_smul_mem_iff
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.FlagEmb GlobalTheory.FlagEmb.LChart
namespace GlobalTheory.FlagEmb.LChart
theorem _root_.solution {k V : Type} [Field k] [AddCommGroup V] [Module k V] {n : ℕ} (c : Fin n → V)
    (hc : LinearIndependent k c) (j : Fin n) (cf : Fin n → k) (d : k) (hcf : ∀ m, j < m → cf m = 0)
    (h : (∑ m, cf m • c m) - d • c j ∈ Submodule.span k (c '' {m | m < j})) : d = cf j := by
  have h1 : (∑ m, cf m • c m) - cf j • c j ∈ Submodule.span k (c '' {m | m < j}) := by
    rw [← Finset.sum_erase_eq_sub (Finset.mem_univ j)]
    refine Submodule.sum_mem _ fun m hm => ?_
    rcases lt_trichotomy m j with hlt | heq | hgt
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hlt, rfl⟩)
    · exact absurd heq (Finset.ne_of_mem_erase hm)
    · rw [hcf m hgt, zero_smul]
      exact Submodule.zero_mem _
  have h2 := Submodule.sub_mem _ h1 h
  rw [sub_sub_sub_cancel_left, ← sub_smul] at h2
  by_contra hne
  have h3 := (Submodule.smul_mem_iff _ (sub_ne_zero.2 hne)).1 h2
  exact hc.notMem_span_image (s := {m | m < j}) (x := j) (lt_irrefl j) h3
end GlobalTheory.FlagEmb.LChart
