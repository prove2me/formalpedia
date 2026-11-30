-- Prove2me | solution 1 for GlobalTheory.Frames.ChgOf.secBC_id_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T02:54:43.581688+00:00
-- url     : https://prove2.me/submissions/1982b78d-182f-437a-9568-f0b1ffc77608

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_UnivFrame
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_0a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsTangentModuleUniversalGroupStatement
import Definitions.hex_93.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeExistsUniqueOfSamePoint
import Theorems.hex_06.hex_ef.Thm_P2M_GlobalTheory_Frames_ChgOf_appLE_id__334371007683
import Theorems.hex_2b.hex_8f.Thm_P2M_GlobalTheory_Frames_ChgOf_spMap_id__05da0a6ac2da

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames
open GlobalTheory GlobalTheory.Frames GlobalTheory.Frames.ChgOf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
namespace GlobalTheory.Frames.ChgOf
theorem _root_.solution {S : Type} [CommRing S] (x : Sp S ⟶ Xo.X) (a : S) (s t : LB.Sec (PPx x)) :
    SecBC (RingHom.id S) a x x s t ↔ ∀ i, t.f i = scal x a i * s.f i := by
  constructor
  · rintro ⟨pm, h1, h2, h3⟩ i
    have hp : pm = 𝟙 _ := by
      rw [spMap_id'] at h2
      erw [Category.comp_id] at h2
      refine pullback.hom_ext ?_ ?_
      · exact h2.trans (Category.id_comp _).symm
      · exact h1.trans (Category.id_comp _).symm
    subst hp
    rw [← h3 i le_rfl]
    exact appLE_id' _ _ _
  · intro h
    refine ⟨𝟙 _, Category.id_comp _, ?_, fun i hi => ?_⟩
    · rw [spMap_id']; exact (Category.id_comp _).trans (Category.comp_id _).symm
    · rw [h i]; exact appLE_id' _ _ _
end GlobalTheory.Frames.ChgOf
