-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.PrimPf.root_of_prim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:34:11.582566+00:00
-- url     : https://prove2.me/submissions/b6f98d2f-1b86-4bcf-8d8a-93c19647ab4f

import Definitions.hex_60.hex_f6.Def_Development_EtaleCohomology_TateTwists_PrimitiveRootsOfUnityBasicIdentities
import Definitions.hex_e4.hex_5e.Def_Development_EtaleCohomology_TateTwists_CyclotomicPrimitiveRootProductIdentitiesOfAdjoin
import Theorems.hex_17.hex_89.Thm_LateralTheory_EtaleFoundations_PrimPf_hom_aeval
import Theorems.hex_98.hex_2b.Thm_P2M_LateralTheory_EtaleFoundations_PrimPf___root_bf3b59d3d60f
import Theorems.hex_03.hex_5f.Thm_P2M_LateralTheory_EtaleFoundations_PrimPf___inj_b66e691eb37e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Finset GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.PrimPf
namespace LateralTheory.EtaleFoundations.PrimPf
theorem _root_.solution {q r a : ℕ} [NeZero q] (hr : 0 < r) (h : IsPrimitiveRoot (μ q ^ a) r) :
    aeval (θ q ^ a) (cyclotomic r ℤ) = 0 :=
  φ_inj q (by rw [hom_aeval (φ q), map_pow, φ_root, map_zero]; exact aeval_cyc hr h)
end LateralTheory.EtaleFoundations.PrimPf
