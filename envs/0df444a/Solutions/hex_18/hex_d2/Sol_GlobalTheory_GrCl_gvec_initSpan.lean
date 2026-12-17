-- Prove2me | solution 1 for GlobalTheory.GrCl.gvec_initSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:09:55.476541+00:00
-- url     : https://prove2.me/submissions/fcbceafe-6886-4382-90ed-08bc1d6445f5

import Mathlib
import Definitions.hex_44.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompGvec
import Definitions.hex_93.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannCellSpanPreserved
import Theorems.hex_ba.hex_27.Thm_GlobalTheory_GrCl_gcellOff_ne
import Theorems.hex_6d.hex_d7.Thm_GlobalTheory_GrCl_gvec_eq_add
import Theorems.hex_89.hex_95.Thm_GlobalTheory_GrCl_gvec_inv
import Theorems.hex_f2.hex_c9.Thm_GlobalTheory_GrCl_gpm_lt_iff
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.LocM GlobalTheory.LieMet GlobalTheory.DRFlag GlobalTheory.GrCl
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.FlagMod (ev tanPull initSpan)
open GlobalTheory.FlagEmb (plN plk lform LeftInv)
open GlobalTheory.ProjSpace (pt)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GrCl
variable {S : Type} [CommRing S] {m a k b : ℕ}
variable {Q : Type} [AddCommGroup Q] [Module S Q]
namespace GlobalTheory.GrCl
theorem _root_.solution (c : Fin m → Q) (w : GPm m a b) (x : GVar m a k b → S) {e : ℕ} (he : e ≤ a ∨ b ≤ e) :
    initSpan S (gvec c w x) e = initSpan S c e := by
  unfold GlobalTheory.FlagMod.initSpan
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨j, hj, rfl⟩
    have hj : (j : ℕ) < e := hj
    rw [SetLike.mem_coe, gvec_eq_add]
    refine Submodule.add_mem _ (Submodule.subset_span ⟨w.1 j, (gpm_lt_iff w he j).2 hj, rfl⟩)
      (Submodule.sum_mem _ fun i _ => ?_)
    by_cases h : gcellOff x i j = 0
    · rw [h, zero_smul]
      exact Submodule.zero_mem _
    · have := gcellOff_ne x h
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w.1 i, (gpm_lt_iff w he i).2 (by omega), rfl⟩)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨j, hj, rfl⟩
    have hj : (j : ℕ) < e := hj
    obtain ⟨l, rfl⟩ := w.1.surjective j
    have hl : (l : ℕ) < e := (gpm_lt_iff w he l).1 hj
    rw [SetLike.mem_coe, gvec_inv c w x l]
    refine Submodule.sub_mem _ (Submodule.subset_span ⟨l, hl, rfl⟩) (Submodule.sum_mem _ fun i _ => ?_)
    by_cases h : gcellOff x i l = 0
    · rw [h, zero_smul]
      exact Submodule.zero_mem _
    · have := gcellOff_ne x h
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, (show (i : ℕ) < e by omega), rfl⟩)
end GlobalTheory.GrCl
