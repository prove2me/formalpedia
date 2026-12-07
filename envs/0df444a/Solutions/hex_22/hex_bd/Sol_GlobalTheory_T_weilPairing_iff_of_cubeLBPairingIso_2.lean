-- Prove2me | solution 2 for GlobalTheory.T.weilPairing_iff_of_cubeLBPairingIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:02:45.045438+00:00
-- url     : https://prove2.me/submissions/5f1cca5a-984a-437f-a4ff-b0d6bf80a3ce

import Mathlib
import Definitions.hex_bf.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilPairingIffOfCubeLBPairingIso
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_56.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilPairingIffOfCubeLBPairingIsoStatement
import Theorems.hex_bb.hex_84.Thm_GlobalTheory_LamF_weilIs_iff_of_lamEq_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Out.Laws → ∀ (K : Type) [Field K] [NumberField K] (A B : Out.PolAV (Sp (𝓞 K))) (f : A.A ⟶ B.A) (g : A.A ⟶ A.A), IsMonHom f → IsMonHom g → LamEq B.L f f A.L g (𝟙 A.A) → ∀ (Tb : Over (Sp (𝓞 K))) (k : ℕ) (x y : Tb ⟶ A.A) (c : Γ(Tb.left, ⊤)ˣ), 0 < k → pnsmulPt k x = toUnit Tb ≫ η[A.A] → pnsmulPt k y = toUnit Tb ≫ η[A.A] → (Out.WeilIs B.A B.L k (x ≫ f) (y ≫ f) c ↔ Out.WeilIs A.A A.L k (x ≫ g) y c) := by
  first | exact @GlobalTheory.LamF.weilIs_iff_of_lamEq_id | exact GlobalTheory.LamF.weilIs_iff_of_lamEq_id | (intros; apply GlobalTheory.LamF.weilIs_iff_of_lamEq_id <;> assumption)
end _root_.GlobalTheory.T
