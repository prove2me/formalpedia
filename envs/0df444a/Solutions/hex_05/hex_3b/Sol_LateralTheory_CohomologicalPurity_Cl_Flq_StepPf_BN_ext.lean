-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.BN_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:55:52.732784+00:00
-- url     : https://prove2.me/submissions/d5eaf5b2-735d-45a8-b492-d75a0ba77781

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_60.hex_6a.Def_Development_EtaleCohomology_KummerTheory_GluePf
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_90.hex_82.Def_Development_EtaleCohomology_CohomologicalPurity_LeafStepPf
import Theorems.hex_27.hex_95.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_map_rs
import Theorems.hex_ee.hex_23.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_BN_of_bd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl LateralTheory.CohomologicalPurity.Cl.Flq LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
variable {R : Type} [CommRing R]
namespace LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
theorem _root_.solution (hE : LeafSNext) {K : Cx R} (hinj : ∀ s, Injective (K.X s)) {X : Scheme.{0}} {U V W : X.Opens} {n : ℤ}
    (h : V ≤ W) : ∀ a ∈ BN K U n V, ∃ b ∈ BN K U n W, rs h b = a := by
  intro a ha
  have := hinj (n - 1)
  have : BN K U n V ≤ (BN K U n W).map ((K.X n).obj.map (X.homOfLE h).op).hom.toAddMonoidHom :=
    (AddSubgroup.closure_le _).2 fun b hb => by
      obtain ⟨c, hc, rfl⟩ := hb
      obtain ⟨c', hc', hrs⟩ := hE R (K.X (n - 1)) X U V W h c hc
      refine ⟨Sec.map (K.d (n - 1) n) c', BN_of_bd ⟨c', hc', rfl⟩, ?_⟩
      show rs h (Sec.map (K.d (n - 1) n) c') = _
      rw [← map_rs, hrs]
  obtain ⟨b, hb, e⟩ := this ha
  exact ⟨b, hb, e⟩
end LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
