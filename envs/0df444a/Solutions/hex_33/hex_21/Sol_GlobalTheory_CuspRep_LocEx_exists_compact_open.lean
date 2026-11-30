-- Prove2me | solution 1 for GlobalTheory.CuspRep.LocEx.exists_compact_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:42:30.305488+00:00
-- url     : https://prove2.me/submissions/f6847ef7-a899-4063-82dd-33d4a61bbb1d

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Definitions.hex_a2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfCharInfCharOfCommute
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Theorems.hex_bf.hex_39.Thm_GlobalTheory_CuspRep_LocEx_continuous_map_pLoc
import Theorems.hex_bc.hex_d4.Thm_GlobalTheory_CuspRep_pLoc_locGL
import Theorems.hex_6e.hex_2f.Thm_GlobalTheory_GLIntegral_exists_isOpen_isCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep Matrix GlobalTheory.PRep GlobalTheory.Published
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.LocEx
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace GlobalTheory.CuspRep.LocEx
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) (L : Subgroup (GL (Fin a) (Af E)))
    (hL : IsOpen (L : Set (GL (Fin a) (Af E)))) : ∃ K : Subgroup (GL (Fin a) (w.adicCompletion E)),
    IsOpen (K : Set (GL (Fin a) (w.adicCompletion E))) ∧ IsCompact (K : Set (GL (Fin a) (w.adicCompletion E))) ∧
      ∀ k ∈ K, locGL E a w k ∈ L := by
  obtain ⟨U, ho, hc⟩ := GlobalTheory.GLIntegral.exists_isOpen_isCompact E a
  have h : IsOpen (((U ⊓ L).comap (locGL E a w) : Subgroup _) : Set (GL (Fin a) (w.adicCompletion E))) :=
    (ho.inter hL).preimage (CuspSub.continuous_locGL w)
  exact ⟨_, h, (hc.image (continuous_map_pLoc w)).of_isClosed_subset (Subgroup.isClosed_of_isOpen _ h)
    fun k hk => ⟨_, hk.1, pLoc_locGL w k⟩, fun k hk => hk.2⟩
end GlobalTheory.CuspRep.LocEx
