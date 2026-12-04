-- Prove2me | solution 1 for GlobalTheory.RelabelCoords.series_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:18:48.973725+00:00
-- url     : https://prove2.me/submissions/d1a926cb-189f-43a3-bf1f-9c0443b75dfe

import Mathlib
import Definitions.hex_1b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WithISelf
import Definitions.hex_2d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsCoordPtFibre
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_33.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsThetaPtDown
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_8f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionMapsCompatibleInLevelStatement
import Definitions.hex_80.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPointsCoordsRelabelledTwistedDataSeries
import Theorems.hex_83.hex_99.Thm_GlobalTheory_Ex_NumD_hom_transport
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Relabel
open GlobalTheory GlobalTheory.RelabelCoords
namespace GlobalTheory.RelabelCoords
theorem _root_.solution {C : Type} [NormedField C] {N N' : NumD C} (J : NumD.Iso N N') {m : ℕ} (hm : Odd m)
    {p : N.QT (m ^ 2)} {p' : N'.QT (m ^ 2)} (h₁ : p'.1.1.toAdd = J.e p.1.1.toAdd) (h₂ : J.Rel p.1.2 p'.1.2) :
    N.tx m p = (J.lam⁻¹ : Cˣ) * N'.tx m p' ∧
      ∀ g g', J.Rel g g' → N.ev m p g = ((J.lam * J.h g.b ^ (m ^ 2))⁻¹ : Cˣ) * N'.ev m p' g' := by
  have H := (NumD.hom_transport C C (RingHom.id C) N N' (TateInh.homOfIso J)).2.2.2.2 m hm p p' h₁ h₂
  refine ⟨?_, fun g g' hg => ?_⟩
  · have e : N'.tx m p' = J.lam * N.tx m p := by
      rw [NumD.tx, NumD.tx, ← J.e.toEquiv.tsum_eq, ← tsum_mul_left]
      exact tsum_congr fun χ => (H χ).1
    rw [e, Units.inv_mul_cancel_left]
  · have e : N'.ev m p' g' = (J.lam * J.h g.b ^ (m ^ 2) : Cˣ) * N.ev m p g := by
      rw [NumD.ev, NumD.ev, ← J.e.toEquiv.tsum_eq, ← tsum_mul_left]
      exact tsum_congr fun χ => (H χ).2 g g' hg
    rw [e, Units.inv_mul_cancel_left]
end GlobalTheory.RelabelCoords
