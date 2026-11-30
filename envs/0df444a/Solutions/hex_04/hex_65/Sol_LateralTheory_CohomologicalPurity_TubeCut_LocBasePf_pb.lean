-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.LocBasePf.pb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:00:49.24318+00:00
-- url     : https://prove2.me/submissions/c594e118-74bf-4184-93e8-9ccea25cc03f

import Definitions.hex_0e.hex_bb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocCutAug
import Definitions.hex_67.hex_3f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocBasePf
import Theorems.hex_9f.hex_ca.Thm_LateralTheory_CohomologicalPurity_TubeCut_LocBasePf_isPullback_of_app
import Theorems.hex_9c.hex_bf.Thm_LateralTheory_CohomologicalPurity_TubeCut_LocBasePf_sq
import Theorems.hex_cb.hex_a9.Thm_LateralTheory_CohomologicalPurity_TubeCut_LocBasePf_snd_chain
import Theorems.hex_10.hex_b1.Thm_LateralTheory_CohomologicalPurity_TubeCut_LocBasePf_c_chain
import Theorems.hex_de.hex_7d.Thm_LateralTheory_CohomologicalPurity_TubeCut_LocBasePf_pt_ext
import Theorems.hex_3e.hex_8c.Thm_LateralTheory_CohomologicalPurity_TubeCut_LocBasePf_lift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut LateralTheory.CohomologicalPurity.TubeCut.LocBasePf
variable {J : Type} [Preorder J] (D : J ⥤ Scheme.{0}) {X : Scheme.{0}} (c : ∀ j, D.obj j ⟶ X)
  (hc : Coc (D ⋙ yoneda) fun j => yoneda.map (c j)) {Y : Scheme.{0}} (g : Y ⟶ X)
namespace LateralTheory.CohomologicalPurity.TubeCut.LocBasePf
theorem _root_.solution : IsPullback ((hocF J).map (α D c hc g)) (aug _ (hc' D c hc g)) (aug _ hc) (sch.map g) := by
  refine isPullback_of_app (sq D c hc g) fun n => isPullback_of_app ?_ fun U => ?_
  · exact NatTrans.congr_app (sq D c hc g) n
  refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · exact NatTrans.congr_app (NatTrans.congr_app (sq D c hc g) n) U
  · rintro x y ⟨h1, h2⟩
    change chn x = chn y
    refine CategoryTheory.Functor.ext ?_ (fun _ _ _ => Subtype.ext (Subsingleton.elim _ _))
    intro i
    refine pt_ext D c g _ _ ?_ ?_
    · exact congrArg (fun z => (chn z).obj i) h1
    · exact (snd_chain D c hc g (chn x) i).trans (h2.trans (snd_chain D c hc g (chn y) i).symm)
  · intro x₂ x₃ h
    have e : ∀ i, ((chn x₂).obj i).2 ≫ c ((chn x₂).obj i).1 = x₃ ≫ g := fun i =>
      (c_chain D c hc (chn x₂) i).trans h
    refine ⟨mkChn (F := (D' D c hc g ⋙ yoneda).flip.obj U) (chn x₂ ⋙ CategoryOfElements.π _)
      (fun i => pullback.lift ((chn x₂).obj i).2 x₃ (e i)) (fun i k f => ?_), ?_, ?_⟩
    · exact lift_map D c hc g _ _ _ x₃ _ _ ((chn x₂).map f).2
    · change chn _ = chn x₂
      refine CategoryTheory.Functor.ext ?_ (fun _ _ _ => Subtype.ext (Subsingleton.elim _ _))
      intro i
      refine Sigma.ext rfl (heq_of_eq ?_)
      change pullback.lift _ _ _ ≫ pullback.fst (c ((chn x₂).obj i).1) g = _
      exact pullback.lift_fst _ _ _
    · change pullback.lift _ _ _ ≫ pullback.snd _ _ = x₃
      exact pullback.lift_snd _ _ _
end LateralTheory.CohomologicalPurity.TubeCut.LocBasePf
