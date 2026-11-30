-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeviChain.cre_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:00:26.741501+00:00
-- url     : https://prove2.me/submissions/2d1fbf47-9d71-4419-8ddf-67a2a85f3f6d

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_67.hex_10.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CanonicalAnticommutationRelationsConsequenceStatement
import Definitions.hex_f9.hex_fb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithBoundary
import Theorems.hex_04.hex_81.Thm_CompanionTheory_D_LK_cre_ne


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
theorem _root_.solution {i : Pos n} (hi : inU lev i) (hx : x ∈ SU V lev) : cre i x ∈ SU V lev := by
  intro A hA j hj
  by_cases e : j = i
  · exact e ▸ hi
  · exact hx _ (CompanionTheory.D.LK.cre_ne hA).2 j (mem_erase.2 ⟨e, hj⟩)
end GlobalTheory.CompanionTheory.LeviChain
