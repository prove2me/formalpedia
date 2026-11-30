-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Hodge.Prism.P_pull_false
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:39:40.765734+00:00
-- url     : https://prove2.me/submissions/8ac2b1ac-b9ec-4593-8fa6-49c83107d086

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_01.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HtpyStOfCxSt
import Theorems.hex_77.hex_a8.Thm_GlobalTheory_CompanionTheory_Hodge_Prism_lab_false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open Simplicial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.Prism
variable {R : Type} [CommRing R] {C D : Type} [Category.{0} C] [Category.{0} D]
  {F : C ⥤ CommAlgCat.{0} R} {G : D ⥤ CommAlgCat.{0} R} (m m' : CoefMap (RingHom.id R) F G) (θ : m.G ⟶ m'.G)
variable (hθ : ∀ T b, m'.α T (mp F (θ.app T) b) = m.α T b)
namespace GlobalTheory.CompanionTheory.Hodge.Prism
theorem _root_.solution (k : ℕ) (z : Cn F k) :
    P G (𝟙 _) (lab (k + 1) (k + 1)) (pulln (cylCoef m m' θ hθ) k z) = pulln m k z := by
  rw [lab_false]
  funext c
  refine (congrArg (fun t ↦ mp G t _) (?_ : c.map _ = 𝟙 _)).trans ((mp_id G _ _).trans ?_)
  · exact (congrArg c.map (Subsingleton.elim _ _)).trans (c.map_id _)
  · rfl
end GlobalTheory.CompanionTheory.Hodge.Prism
