-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeviChain.bd_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:29:21.291737+00:00
-- url     : https://prove2.me/submissions/c91b84df-25d2-4b94-83d1-033233b40919

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_67.hex_10.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CanonicalAnticommutationRelationsConsequenceStatement
import Definitions.hex_f9.hex_fb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithBoundary
import Theorems.hex_64.hex_d0.Thm_GlobalTheory_CompanionTheory_LeviChain_bd_allT
import Theorems.hex_6a.hex_2c.Thm_GlobalTheory_CompanionTheory_LeviChain_part_one
import Theorems.hex_ab.hex_30.Thm_GlobalTheory_CompanionTheory_LeviChain_part_two
import Theorems.hex_d6.hex_f9.Thm_GlobalTheory_CompanionTheory_LeviChain_Dl_apply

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
theorem _root_.solution (E : Fin n → Fin n → Module.End ℂ V) (hx : x ∈ SU V lev) : bd (allT n) E x = Dl lev E x := by
  rw [Dl_apply, bd_allT, part_one E hx, part_two hx]
end GlobalTheory.CompanionTheory.LeviChain
