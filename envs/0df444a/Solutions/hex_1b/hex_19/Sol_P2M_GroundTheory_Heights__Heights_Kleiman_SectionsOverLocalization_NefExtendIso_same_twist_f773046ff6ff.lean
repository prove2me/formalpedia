-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_NefExtendIso_same_twist_f773046ff6ff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:38:13.961799+00:00
-- url     : https://prove2.me/submissions/d5a2d337-9724-4479-912d-ad65915adc18

import Mathlib
import Definitions.hex_fc.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_NefExtendIsoSt
import Definitions.hex_35.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExtendTwist
import Definitions.hex_72.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PNefExtendIso
import Theorems.hex_aa.hex_30.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_NefExtendIso_span_same_93fc69a6f240

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.NefExtendIso
variable {S : Type} [CommRing S] {F : Type} [Field F] [Algebra S F] {Ω : Type} [Field Ω] [Algebra S Ω]
  [Algebra F Ω] [IsScalarTower S F Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.NefExtendIso
theorem _root_.solution (hφ : Function.Bijective (algebraMap S F)) {A A' : Kleiman.SubSystem S x Ω}
    {B B' : Kleiman.SubSystem F x Ω} (h : Same A B) (h' : Same A' B') :
    Same (A.twist A') (B.twist B') := by
  intro I
  have hX : {z : Ω | ∃ q ∈ A'.sub I, ∃ y ∈ A.sub I, z = q • y} =
      {z : Ω | ∃ q ∈ B'.sub I, ∃ y ∈ B.sub I, z = q • y} := by
    ext z
    constructor
    · rintro ⟨q, hq, y, hy, rfl⟩
      exact ⟨q, (Set.ext_iff.mp (h' I) q).mp hq, y, (Set.ext_iff.mp (h I) y).mp hy, rfl⟩
    · rintro ⟨q, hq, y, hy, rfl⟩
      exact ⟨q, (Set.ext_iff.mp (h' I) q).mpr hq, y, (Set.ext_iff.mp (h I) y).mpr hy, rfl⟩
  change ((Submodule.span (Kleiman.chartRing S x I) {z : Ω | ∃ q ∈ A'.sub I, ∃ y ∈ A.sub I, z = q • y} :
      Submodule _ Ω) : Set Ω) =
    (Submodule.span (Kleiman.chartRing F x I) {z : Ω | ∃ q ∈ B'.sub I, ∃ y ∈ B.sub I, z = q • y} :
      Submodule _ Ω)
  rw [← hX, span_same hφ]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.NefExtendIso
