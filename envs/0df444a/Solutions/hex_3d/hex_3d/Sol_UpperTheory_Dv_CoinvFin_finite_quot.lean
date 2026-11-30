-- Prove2me | solution 1 for UpperTheory.Dv.CoinvFin.finite_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:52:59.75936+00:00
-- url     : https://prove2.me/submissions/f9145429-0844-41a4-8b86-e5563d4b038a

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_09.hex_18.Def_Development_AutomorphicArithmetic_LocalEmbeddings_CoinvFin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Topology Filter
open UpperTheory UpperTheory.Dv UpperTheory.Dv.CoinvFin
variable {G V W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
namespace UpperTheory.Dv.CoinvFin
theorem _root_.solution {K K' : Subgroup G} (c : IsCompact (K : Set G)) (o : IsOpen (K' : Set G)) :
    Finite (K ⧸ K'.subgroupOf K) := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 c
  exact Subgroup.quotient_finite_of_isOpen _ (Subgroup.subgroupOf_isOpen K K' o)
end UpperTheory.Dv.CoinvFin
