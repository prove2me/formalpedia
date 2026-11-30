-- Prove2me | solution 1 for GlobalTheory.Diag.exists_prod_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:53:46.45847+00:00
-- url     : https://prove2.me/submissions/e8a36318-d2f2-4abc-bffb-c781d4ef860e

import Mathlib
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Theorems.hex_91.hex_fb.Thm_GlobalTheory_Diag_epsVec_sum
import Theorems.hex_3a.hex_46.Thm_GlobalTheory_Diag_left_eq_epsScaleR_iff
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Semi.Rosenlicht
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR epsScaleR IsTangent IsLieComb IsLieBasis OAct epsPt
  IsLieEigen LieMult)
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open TrivSqZeroExt (inl inr)
open GlobalTheory GlobalTheory.Diag
variable {S : Scheme.{0}} {R : Type} [CommRing R] {g : Sp (DualNumber R) ⟶ S}
  {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
namespace GlobalTheory.Diag
theorem _root_.solution (hg : ∀ a : R, g = spMap (epsScaleR a) ≫ g) {n : ℕ} (a : Fin n → R)
    (c : Fin n → (X →+ R)) (w : Over.mk g ⟶ splitTorus S X) :
    (∃ u : Fin n → (Over.mk g ⟶ splitTorus S X),
      (∀ i, (u i).left = spMap (epsScaleR (a i)) ≫ (epsVec g (c i)).left) ∧ w = (List.ofFn u).prod) ↔
      w = epsVec g (∑ i, a i • c i) := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' : ∀ i, u i = epsVec g (a i • c i) := fun i =>
      (left_eq_epsScaleR_iff (a i) (hg (a i)) (c i) (u i)).1 (hu i)
    rw [epsVec_sum]
    exact congrArg (fun f => (List.ofFn f).prod) (funext hu')
  · rintro rfl
    exact ⟨fun i => epsVec g (a i • c i),
      fun i => (left_eq_epsScaleR_iff (a i) (hg (a i)) (c i) _).2 rfl, epsVec_sum _⟩
end GlobalTheory.Diag
