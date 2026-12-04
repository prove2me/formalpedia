-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgCOBlock.LeviBd.lF_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:32:54.811668+00:00
-- url     : https://prove2.me/submissions/5b6d6558-eaec-4a1e-b87a-a612a3e606fd

import Mathlib
import Definitions.hex_53.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_Bdy
import Definitions.hex_4f.hex_46.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_OrderedCreationCommutesPastLevi
import Definitions.hex_40.hex_de.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithTotalBoundary
import Theorems.hex_c1.hex_ea.Thm_GlobalTheory_CompanionTheory_RgCOBlock_LeviBd_adL_mul_lift
import Theorems.hex_4d.hex_9b.Thm_GlobalTheory_CompanionTheory_RgCOBlock_LeviBd_lift_mul
import Theorems.hex_9a.hex_59.Thm_GlobalTheory_CompanionTheory_RgCOBlock_LeviBd_lift_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
open Formalism.REAL (GlRel KHighest IsWeight qdet Tm qminor)
open CompanionTheory.D.LK (Pos Cn ann cre lift bd cpt allT wt ev)
open CompanionTheory.RgExh CompanionTheory.RgExh.U
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open GlobalTheory.CompanionTheory.RgCOBlock
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgCOBlock GlobalTheory.CompanionTheory.RgCOBlock.LeviBd
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.RgCOBlock.LeviBd
theorem _root_.solution (E : Fin n → Fin n → Module.End ℂ V) (p q : Fin n) (T : Module.End ℂ V) :
    (lF E p q * (lift n T : Module.End ℂ (Cn n V)) - (lift n T : Module.End ℂ (Cn n V)) * lF E p q : Module.End ℂ (Cn n V)) =
      lift n (E p q * T - T * E p q) := by
  rw [lF, add_mul, mul_add, adL_mul_lift, lift_sub, lift_mul, lift_mul]
  abel
end GlobalTheory.CompanionTheory.RgCOBlock.LeviBd
