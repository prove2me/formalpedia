-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.max_slope_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:21:56.112653+00:00
-- url     : https://prove2.me/submissions/6fc088d4-d435-40e6-8f58-3c9586c1fa63

import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_34.hex_32.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedMaxSlopeLe
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_70.hex_a9.Thm_Formalism_HN_slope_characterization
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution {R V E : Type} [Ring R] [AddCommGroup V] [Module R V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (ρ : V →+ E) (L N : Submodule R V)
    (hL : Formalism.HN.IsLat ρ L) (hNL : N ≤ L) (hN : N ≠ ⊥) :
    Formalism.HN.muMax ρ N ≤ Formalism.HN.muMax ρ L := by
  have hLne : L ≠ ⊥ := fun h => hN (le_bot_iff.1 (h ▸ hNL))
  have hzl : (Formalism.HN.zl ρ N : Set E) ⊆ (Formalism.HN.zl ρ L : Set E) := by
    rintro x ⟨y, hy, rfl⟩
    exact ⟨y, hNL hy, rfl⟩
  have hNlat : Formalism.HN.IsLat ρ N := by
    refine ⟨hL.1.mono hNL, ?_⟩
    have := hL.2
    exact DiscreteTopology.of_subset (s := (Formalism.HN.zl ρ L : Set E)) inferInstance hzl
  have cL := (Formalism.HN.slope_characterization R V E ρ L hL hLne).1 (Formalism.HN.muMax ρ L)
  have cN := (Formalism.HN.slope_characterization R V E ρ N hNlat hN).1 (Formalism.HN.muMax ρ L)
  exact cN.2 fun M hM => cL.1 le_rfl M (hM.trans hNL)
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
