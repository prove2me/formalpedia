-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.SF.blk_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:28:31.779241+00:00
-- url     : https://prove2.me/submissions/c82ad72f-8f27-4bf8-9dfe-5434cb323868

import Definitions.hex_09.hex_54.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_ChainWithExtensionOfSplit
import Definitions.hex_ab.hex_65.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_SurjectionOfRankOneIdempotent
import Definitions.hex_51.hex_ee.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_IdempotentRankOneAtPoint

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
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SF
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.ringDataObjects
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {X d G : Type}
  [Fintype d] [DecidableEq d] [Group G] {t : ℕ} {bl : d → Fin (t + 1)} {T : Subalgebra O (X → O)}
  {r₀ : G →* (X → Matrix d d O)} {π : X} {χ₁ ε : G →* Oˣ} {g₀ : G} {eB e₁ s : X → Matrix d d O}
  {D : RingData O X d G t bl}
namespace Formalism.RepresentationBoundsCohomology.SF
theorem _root_.solution (D : RingData O X d G t bl) (c : Fin (t + 1)) (hc : Fintype.card {a // bl a = c} = 1) (a : D.R') :
    ∃ y : O, ∀ m : blockRestrictedRepresentationType bl D.ρk c, a • m = y • m := by
  have hs : Subsingleton {a // bl a = c} := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hc)
  obtain ⟨i0⟩ : Nonempty {a // bl a = c} := Fintype.card_pos_iff.mp (by rw [hc]; norm_num)
  refine ⟨D.ρk c a i0 i0, fun m => funext fun i => ?_⟩
  show ∑ j, D.ρk c a i j • (m j : KO O) = D.ρk c a i0 i0 • (m i : KO O)
  rw [Fintype.sum_subsingleton _ i, hs.elim i i0]
end Formalism.RepresentationBoundsCohomology.SF
