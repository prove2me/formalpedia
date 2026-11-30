-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeviChain.dT_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:02:54.926729+00:00
-- url     : https://prove2.me/submissions/41523207-7531-4015-b75b-7ce21717face

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_67.hex_10.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CanonicalAnticommutationRelationsConsequenceStatement
import Definitions.hex_f9.hex_fb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithBoundary
import Theorems.hex_97.hex_37.Thm_GlobalTheory_CompanionTheory_LeviChain_dT_pos
import Theorems.hex_f1.hex_b9.Thm_GlobalTheory_CompanionTheory_LeviChain_dT_neg
import Theorems.hex_29.hex_e5.Thm_GlobalTheory_CompanionTheory_LeviChain_cre_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset CompanionTheory.RgExh CompanionTheory.RgExh.U
open CompanionTheory.D.LK (Pos Cn ann cre lift bd om cpt allT LocFin)
open Formalism.REAL (GlRel KHighest IsWeight)
open CompanionTheory.D.DSIC (KUnit)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviChain
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {lev : Fin n → ℕ} {x : Cn n V}
namespace GlobalTheory.CompanionTheory.LeviChain
theorem _root_.solution (a b : Fin n) (hx : x ∈ SU V lev) : dT lev a b x ∈ SU V lev := by
  by_cases h : tau lev a b
  · rw [dT_pos h]; exact cre_mem (i := ⟨(a, b), h.1⟩) h.2 hx
  · rw [dT_neg h]; exact zero_mem _
end GlobalTheory.CompanionTheory.LeviChain
