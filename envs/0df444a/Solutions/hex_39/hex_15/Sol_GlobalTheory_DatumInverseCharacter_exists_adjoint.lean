-- Prove2me | solution 1 for GlobalTheory.DatumInverseCharacter.exists_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T13:44:07.440583+00:00
-- url     : https://prove2.me/submissions/16fdbdb1-b8ea-4f5c-adb0-a95ff59803c3

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_b5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsQuotEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DatumInverseCharacter
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.DatumInverseCharacter
theorem _root_.solution (D : Datum H) (f : D.La →ₗ[𝓞 E] D.La) :
    ∃ f' : D.La →ₗ[𝓞 E] D.La, ∀ u v, D.EF (f' u) v = D.EF u (f v) := by
  let e := Equiv.ofBijective _ D.unimod
  have hE : ∀ φ, D.EF (e.symm φ) = φ := fun φ => e.apply_symm_apply φ
  refine ⟨{ toFun := fun u => e.symm ((D.EF u).comp (f.restrictScalars ℤ)),
            map_add' := fun x y => D.unimod.1 ?_,
            map_smul' := fun a x => D.unimod.1 ?_ }, fun u v => ?_⟩
  · simp only [hE, map_add, LinearMap.add_comp]
  · rw [hE]
    ext v
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, RingHom.id_apply]
    rw [D.adj, D.adj, LinearMap.congr_fun (hE _)]
    simp [map_smul]
  · exact LinearMap.congr_fun (hE ((D.EF u).comp (f.restrictScalars ℤ))) v
end GlobalTheory.DatumInverseCharacter
