-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JS.IsLatSeq.res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:08:24.43941+00:00
-- url     : https://prove2.me/submissions/79db1196-26af-477c-b284-2cbd5164bc57

import Definitions.hex_53.hex_34.Def_Formalism_WachLatticeTwists_TorsionKernelSplitting_TorsionKernelProofs_TheoremNFiveTopSplit
import Definitions.hex_77.hex_dc.Def_Formalism_WachLatticeTwists_TorsionKernelSplitting_TorsionKernelProofs_TorsionLeHZero
import Definitions.hex_96.hex_de.Def_Formalism_WachLatticeTwists_TorsionKernelSplitting_TorsionKernelProofs_TheoremNFiveTopSplitHZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JS
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR
namespace Formalism.RepresentationBoundsCohomology.JS
namespace IsLatSeq
theorem _root_.solution {O G T₂ V A : Type*} [CommRing O] [Group G] [AddCommGroup T₂] [Module O T₂]
    [AddCommGroup V] [Module O V] [AddCommGroup A] [Module O A]
    {ρ₂ : Representation O G T₂} {ρV : Representation O G V} {ρA : Representation O G A}
    {i : T₂ →ₗ[O] V} {q : V →ₗ[O] A} (h : IsLatSeq ρ₂ ρV ρA i q) (D : Subgroup G) :
    IsLatSeq (resRep ρ₂ D) (resRep ρV D) (resRep ρA D) i q :=
  ⟨h.1, h.2.1, fun g m => h.2.2.1 (g : G) m, fun g m => h.2.2.2 (g : G) m⟩
end IsLatSeq
end Formalism.RepresentationBoundsCohomology.JS
