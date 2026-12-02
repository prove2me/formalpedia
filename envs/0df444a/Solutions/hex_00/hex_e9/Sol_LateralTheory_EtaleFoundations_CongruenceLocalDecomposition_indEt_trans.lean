-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.CongruenceLocalDecomposition.indEt_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:40:06.374691+00:00
-- url     : https://prove2.me/submissions/e55bcb6b-eb4d-455a-9121-6ee657697448

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_6a.hex_06.Def_Development_EtaleCohomology_TateTwists_EtaleChapterCThree
import Definitions.hex_4d.hex_28.Def_Development_EtaleCohomology_TateTwists_EtaleChapterCTwo
import Definitions.hex_c8.hex_9e.Def_Development_EtaleCohomology_TateTwists_FinitaryBaseChangeInjective
import Definitions.hex_5b.hex_d2.Def_Development_EtaleCohomology_TateTwists_FinitaryFilteredColimit
import Definitions.hex_a5.hex_98.Def_Development_EtaleCohomology_TateTwists_FinitaryLowerBound
import Definitions.hex_d2.hex_a5.Def_Development_EtaleCohomology_TateTwists_StrictHenselianEtaleSection
import Definitions.hex_ac.hex_86.Def_Development_EtaleCohomology_TateTwists_EtaleChapterAFive
import Definitions.hex_cd.hex_50.Def_Development_EtaleCohomology_TateTwists_StrictHenselianAcyclic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct GlobalTheory.EtC GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.CongruenceLocalDecomposition
namespace LateralTheory.EtaleFoundations.CongruenceLocalDecomposition
theorem _root_.solution (R B A : Type) [CommRing R] [CommRing B] [CommRing A] [Algebra R B] [Algebra B A] [Algebra R A]
    [IsScalarTower R B A] [Algebra.Etale R B] (h : IndEt B A) : IndEt R A := by
  obtain ⟨J, _, _, D, t, s, hs, hj⟩ := h
  refine ⟨J, inferInstance, inferInstance, D, (Functor.const J).map (CommRingCat.ofHom (algebraMap R B)) ≫ t, s, hs,
    fun j => ⟨?_, ?_⟩⟩
  · have h1 : RingHom.Etale (t.app j).hom := (hj j).1
    have h0 : RingHom.Etale (algebraMap R B) := RingHom.etale_algebraMap.2 inferInstance
    exact RingHom.Etale.stableUnderComposition (algebraMap R B) (t.app j).hom h0 h1
  · rw [NatTrans.comp_app, Category.assoc, (hj j).2, IsScalarTower.algebraMap_eq R B A]
    rfl
end LateralTheory.EtaleFoundations.CongruenceLocalDecomposition
