-- Prove2me | solution 1 for WeilConjectures.Etale.lerayIndependentNatIso_clopen_degreeZero_diagram
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:11:22.528805+00:00
-- url     : https://prove2.me/submissions/98c7f637-323c-4165-9a23-084d654927cc

import Mathlib
import Definitions.hex_c7.hex_ca.Def_WeilConjectures_Etale_LerayIndependentNatIsoClopenDegreeZeroDiagramDefs
import Theorems.hex_27.hex_96.Thm_WeilConjectures_Etale_lerayDominatedNatIso_clopen_degreeZero_diagram
import Theorems.hex_3e.hex_4c.Thm_WeilConjectures_Etale_lerayDominatedNatIso_id
import Theorems.hex_69.hex_6a.Thm_WeilConjectures_Etale_lerayIndependentNatIso_eq_of_dominating

attribute [local instance] WeilConjectures.Etale.gdShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayIndependentNatIso_clopen_degreeZero_diagram`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- Change of model between $(1,jp)$ and a clopen $(j,p)$ in degree zero -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X P S : Scheme.{0}} (w : S ⟶ Spec (.of K)) (j : X ⟶ P) [IsOpenImmersion j] [IsClosedImmersion j]
    (p : P ⟶ S) [IsFinite p] [LocallyOfFiniteType ((j ≫ p) ≫ w)] [LocallyOfFiniteType (p ≫ w)]
    [TopologicalSpace.NoetherianSpace X] (hjp : LocallyProjective K (j ≫ p)) (hp : LocallyProjective K p)
    (h : 𝟙 X ≫ j ≫ p = j ≫ p) (h1 : LocallyProjective K (𝟙 X)) (hj : LocallyProjective K j)
    (H1 : IsPullback (𝟙 X) (𝟙 X) (𝟙 X) (𝟙 X)) (H : IsPullback (𝟙 X) (𝟙 X) j j)
    (gT : X ⟶ Spec (.of K)) [LocallyOfFiniteType gT] {D : Type*} [Category* D]
    (G : D ⥤ SmallEtaleAbelianSheaf X) (hG : LerayLevelDiagram (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0)) (ν : D) :
    let Λ := G.obj ν
    (lerayIndependentNatIso w (𝟙 X) (j ≫ p) j p hjp hp h (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0)
        hG).hom.app ν ≫
      (derivedPush p).map ((exactPlusSingleNatIso (shriek j) 0).hom.app Λ) ≫
      (rightDerivedExactNatIso (smallEtalePushforward p)).hom.app ((Sp _ 0).obj ((shriek j).obj Λ)) ≫
      (exactPlusSingleNatIso (smallEtalePushforward p) 0).hom.app ((shriek j).obj Λ) =
    (derivedPush (j ≫ p)).map ((exactPlusSingleNatIso (shriek (𝟙 X)) 0).hom.app Λ) ≫
      (rightDerivedExactNatIso (smallEtalePushforward (j ≫ p))).hom.app ((Sp _ 0).obj ((shriek (𝟙 X)).obj Λ)) ≫
      (exactPlusSingleNatIso (smallEtalePushforward (j ≫ p)) 0).hom.app ((shriek (𝟙 X)).obj Λ) ≫
      (Sp _ 0).map ((smallEtalePushforward (j ≫ p)).map ((shriekIdIso X).hom.app Λ) ≫
        (smallEtalePushforwardComp j p).inv.app Λ ≫
        (smallEtalePushforward p).map ((ShriekFin.clopenIso j).inv.app Λ)) := by
  intro Λ
  rw [lerayIndependentNatIso_eq_of_dominating w (𝟙 X) (j ≫ p) j p hjp hp h (𝟙 X) (𝟙 X) j h1 hj h H1 H gT,
    lerayDominatedNatIso_id (𝟙 X) (j ≫ p) h1 H1]
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.inv, eqToIso.hom,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact lerayDominatedNatIso_clopen_degreeZero_diagram j hj p H G hG ν

end WeilConjectures.Etale
end

end
