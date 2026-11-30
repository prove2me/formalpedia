-- Prove2me | solution 1 for GlobalTheory.SecRingIso.hom_ext_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:34:31.207238+00:00
-- url     : https://prove2.me/submissions/0d5e4c3f-0461-47df-a10d-38aa9d554bcc

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.SecRingIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor LBGerm TopologicalSpace
variable {X X' Y Z : Scheme.{0}}
namespace GlobalTheory.SecRingIso
theorem _root_.solution {A : CommRingCat.{0}} {p q : Z ⟶ Spec A}
    (h : ∀ (a : A) (z : Z), gs (𝟙 Z) z ⊤ (p.appTop.hom ((Scheme.ΓSpecIso A).inv.hom a)) =
      gs (𝟙 Z) z ⊤ (q.appTop.hom ((Scheme.ΓSpecIso A).inv.hom a))) : p = q := by
  refine ext_of_isAffine (CommRingCat.hom_ext (RingHom.ext fun b => ?_))
  obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv).2 b
  exact fn_ext fun z _ => h a z
end GlobalTheory.SecRingIso
