-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.compactH_curve_vanishing_of_nsmul_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:25:49.95446+00:00
-- url     : https://prove2.me/submissions/a3b4a5a4-aec6-449f-adde-643736ca44b3

import Mathlib
import Definitions.hex_1e.hex_84.Def_WeilConjectures_Etale_LambdaInjKill
import Definitions.hex_34.hex_b7.Def_WeilConjectures_P1Proper_ElemFibTorsion
import Definitions.hex_24.hex_19.Def_WeilConjectures_Etale_CohColimEtaleHeavy1
import Definitions.hex_16.hex_fa.Def_WeilConjectures_Etale_TorsionColimitGlobalSectionsHeavy2
import Theorems.hex_fe.hex_87.Thm_WeilConjectures_Etale_CurveCd_hc_vanishing_field_curve_ell_prime
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.compactH_curve_vanishing_of_nsmul_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.HenselPair

namespace WeilConjectures.CurveTrace.Nonreduced

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in

/-- Vanishing of compactly supported cohomology of a curve above twice its dimension -/
theorem _root_.solution
    {K : Type} [Field K] [IsAlgClosed K] {U P : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] (g : P ⟶ Spec (.of K)) [IsProper g]
    (d : ℕ) (hd1 : d ≤ 1) (hd : topologicalKrullDim U ≤ d)
    (n : ℕ) (hn : (n : K) ≠ 0) (F : SmallEtaleAbelianSheaf U)
    (hN : n • 𝟙 F = 0) (r : ℕ) (hr : 2 * d < r) :
    Subsingleton (SmallEtaleCohomology P ((shriek j).obj F) r) := by
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian g
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace g
  have : QuasiSeparatedSpace P := quasiSeparatedSpace_of_quasiSeparated g
  have : IsNoetherian P := {}
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian (j ≫ g)
  have hc : ∀ G : SmallEtaleAbelianSheaf U, IsConstructibleTorsion G → n • 𝟙 G = 0 →
      Subsingleton (Ext (freeSheaf (smallEtaleSiteTopology P) (topEtale P))
        ((shriek j).obj G) r) := by
    intro G hG hNG
    have h := WeilConjectures.Etale.CurveCd.hc_vanishing_field_curve_ell_prime j g d hd1 hd n hn G hG hNG r hr
    exact (WeilConjectures.P1Proper.ElemFib.extTopEquiv _ r).injective.subsingleton
  suffices H : Subsingleton (Ext (freeSheaf (smallEtaleSiteTopology P) (topEtale P))
      ((shriek j).obj F) r) from
    (WeilConjectures.P1Proper.ElemFib.extTopEquiv _ r).symm.injective.subsingleton
  refine subsingleton_of_forall_eq 0 fun ξ ↦ ?_
  have hn0 : n ≠ 0 := fun h ↦ hn (by rw [h, Nat.cast_zero])
  have hF : IsTorsionSheaf F :=
    LambdaInj.isTorsionSheaf_of_nsmul_id (Nat.pos_of_ne_zero hn0) hN
  obtain ⟨Kc, _, _, D, c, ⟨hcol⟩, ⟨e⟩, hD⟩ := TorsionColim.exists_isColimit_constructible F hF
  let L := shriek j
  have : PreservesColimitsOfSize.{1, 1} L := (shriekAdj j).leftAdjoint_preservesColimits
  have hc' : IsColimit (L.mapCocone c) := isColimitOfPreserves L hcol
  obtain ⟨k, x, hx⟩ := (CohColim.extCommutes_topL r hc').surj (CohColim.push (L.map e.inv) ξ)
  have hx' : CohColim.push (L.map (c.ι.app k)) x = CohColim.push (L.map e.inv) ξ := hx
  let ι : D.obj k ⟶ F := c.ι.app k ≫ e.hom
  have hee : CohColim.push (L.map e.hom) (CohColim.push (L.map e.inv) ξ) = ξ := by
    rw [CohColim.push_push, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      CohColim.push_apply, Ext.comp_mk₀_id]
  have hξ : ξ = CohColim.push (L.map ι) x := by
    rw [Functor.map_comp, ← CohColim.push_push, hx']
    exact hee.symm

  let Dk := D.obj k
  let qπ := cokernel.π (n • 𝟙 Dk)
  have hι0 : (n • 𝟙 Dk) ≫ ι = 0 := by
    rw [Preadditive.nsmul_comp, Category.id_comp, ← Category.comp_id ι, ← Preadditive.comp_nsmul,
      hN, comp_zero]
  let ι' : cokernel (n • 𝟙 Dk) ⟶ F := cokernel.desc _ ι hι0
  have hqι : qπ ≫ ι' = ι := cokernel.π_desc _ _ _
  have hD' : IsConstructibleTorsion (cokernel (n • 𝟙 Dk)) :=
    isConstructibleTorsion_cokernel _ (hD k) (hD k)
  have hnD' : n • 𝟙 (cokernel (n • 𝟙 Dk)) = 0 := by
    rw [← cancel_epi qπ, comp_zero, Preadditive.comp_nsmul, Category.comp_id,
      ← Category.id_comp qπ, ← Preadditive.nsmul_comp, cokernel.condition]
  have h0 := hc _ hD' hnD'
  rw [hξ, ← hqι, L.map_comp, ← CohColim.push_push,
    Subsingleton.elim (CohColim.push (L.map qπ) x) 0, map_zero]

end WeilConjectures.CurveTrace.Nonreduced
end

end
