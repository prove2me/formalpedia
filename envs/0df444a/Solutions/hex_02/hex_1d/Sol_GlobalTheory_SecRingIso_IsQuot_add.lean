-- Prove2me | solution 1 for GlobalTheory.SecRingIso.IsQuot.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:12:30.397806+00:00
-- url     : https://prove2.me/submissions/372a0654-db05-44b9-a223-b6c7b72d3525

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
import Theorems.hex_3b.hex_09.Thm_GlobalTheory_SecRingIso_sv_mul
import Theorems.hex_70.hex_85.Thm_GlobalTheory_SecRingIso_sv_add
import Theorems.hex_13.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_add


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
variable {X X' Y Z : Scheme.{0}} {L : LB X} {L' : LB X'} {n m k : ℕ}
variable {θ : ∀ n : ℕ, 1 ≤ n → (H0 L' n ≃ H0 L n)} {φ φ₁ φ₂ : Z ⟶ X} {ψ : Z ⟶ X'}
variable {hn : 1 ≤ n} {s : H0 L' n}
namespace GlobalTheory.SecRingIso
namespace IsQuot
theorem _root_.solution {W : X.Opens} {t u : H0 L n} {t' u' : H0 L m} {p p₁ p₂ q : H0 L k} {f f' : Γ(X, W)}
    (h : IsQuot t u W f) (h' : IsQuot t' u' W f') (hp₁ : ∀ j, fn p₁ j = fn t j * fn u' j)
    (hp₂ : ∀ j, fn p₂ j = fn u j * fn t' j) (hp : ∀ j, fn p j = fn p₁ j + fn p₂ j)
    (hq : ∀ j, fn q j = fn u j * fn u' j) : IsQuot p q W (f + f') := fun x j hx hj => by
  rw [sv_add hp (𝟙 X) x hj, sv_mul hp₁ (𝟙 X) x hj, sv_mul hp₂ (𝟙 X) x hj, sv_mul hq (𝟙 X) x hj,
    gs_add (𝟙 X) x W hx, h x j hx hj, h' x j hx hj]
  ring
end IsQuot
end GlobalTheory.SecRingIso
