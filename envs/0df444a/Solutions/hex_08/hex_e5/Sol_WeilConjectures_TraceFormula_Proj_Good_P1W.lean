-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Proj.Good.P1W
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:13:28.829139+00:00
-- url     : https://prove2.me/submissions/8121d985-740d-4ea7-870d-da4daaffb5b0

import Mathlib
import Definitions.hex_96.hex_23.Def_WeilConjectures_TraceFormula_ProjGoodFinite
import Definitions.hex_63.hex_ac.Def_WeilConjectures_TraceFormula_ProjP1NInduction
import Theorems.hex_d3.hex_76.Thm_WeilConjectures_TraceFormula_Proj_bijective_resGabberAffine_of_bc
import Theorems.hex_27.hex_3e.Thm_WeilConjectures_TraceFormula_Proj_isIso_higherDirectImageBaseChange_P1
import Theorems.hex_70.hex_45.Thm_WeilConjectures_TraceFormula_Proj_isTorsion_homology_push
import Theorems.hex_05.hex_4d.Thm_WeilConjectures_TraceFormula_Proj_PhiGood_of_isGE
import Theorems.hex_46.hex_d5.Thm_WeilConjectures_TraceFormula_Proj_PhiGood_single_of_res

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Proj.Good.P1W`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale DerivedCategory

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.Etale.LambdaInj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale


/-- Good restriction maps pass to the projective line -/
theorem _root_.solution {W W₀ : Scheme.{0}} (g : W₀ ⟶ W) [IsClosedImmersion g] [IsLocallyNoetherian W]
    [CompactSpace W] [QuasiSeparatedSpace W] (hW : HasESurj W) (hg : Good g) :
    Good (WeilConjectures.TraceFormula.Proj.P1W.map g) := by
  intro F hF q
  have h := WeilConjectures.TraceFormula.Proj.P1W.isPullback_map g
  let R := injectiveResolution F
  let R' := injectiveResolution ((smallEtalePullback (WeilConjectures.TraceFormula.Proj.P1W.map g)).obj F)
  have hbc : ∀ n, IsIso (higherDirectImageBaseChange h n F) := fun n ↦
    isIso_higherDirectImageBaseChange_P1 (WeilConjectures.TraceFormula.Proj.P1W.isPullback W) h hW n F hF
  have : (Q.obj ((cxPush (WeilConjectures.TraceFormula.Proj.P1W.π W)).obj R.cochainComplex)).IsGE 0 := inferInstance
  have hX : ΦGood (res g) (VT (topEtale W)) (Q.obj ((cxPush (WeilConjectures.TraceFormula.Proj.P1W.π W)).obj R.cochainComplex)) :=
    WeilConjectures.TraceFormula.Proj.PhiGood.of_isGE (res g) (VT (topEtale W)) HenselPair.IsTorsionSheaf
      (fun e hA ↦ isTorsionSheaf_of_iso e hA)
      (fun A n hA ↦ WeilConjectures.TraceFormula.Proj.PhiGood_single_of_res g (hg A hA) n)
      (isGE_res_obj g) (isLE_res_VT g _) _ 0 (isTorsion_homology_push R hF)
  exact bijective_resGabberAffine_of_bc h R R' (descG _ R R') (descG_comm _ R R') hbc hX q

end WeilConjectures.TraceFormula.Proj
end

end
