-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SncRefine.smooth_coords_of_denominators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:35:27.578412+00:00
-- url     : https://prove2.me/submissions/44d3582a-cade-4929-b571-0464d64be224

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_34.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartOfSmoothCoords
import Definitions.hex_b2.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncModelReindexedCoords
import Theorems.hex_00.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_SncRefine_formallyEtale_of_denominators
import Theorems.hex_45.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_SncRes_coords_of_formallyEtale
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncRefine
namespace GlobalTheory.CompanionTheory.Ar.SncRefine
theorem _root_.solution {Ω : Type} [Field Ω] [Algebra ℚ Ω] {S S' : Subalgebra ℚ Ω} (hle : S ≤ S')
    (hfg : S'.FG) (hS : Algebra.Smooth ℚ S)
    (hden : ∀ q : Ideal S', q.IsPrime → ∀ t : S',
      ∃ u v : S, Subalgebra.inclusion hle u ∉ q ∧ (v : Ω) = (u : Ω) * t)
    {e : ℕ} (z : Fin e → S) (h₁ : LinearIndependent S fun i => KaehlerDifferential.D ℚ S (z i))
    (h₂ : Submodule.span S (Set.range fun i => KaehlerDifferential.D ℚ S (z i)) = ⊤) :
    Algebra.Smooth ℚ S' ∧
      LinearIndependent S' (fun i => KaehlerDifferential.D ℚ S' (Subalgebra.inclusion hle (z i))) ∧
      Submodule.span S' (Set.range fun i => KaehlerDifferential.D ℚ S' (Subalgebra.inclusion hle (z i))) = ⊤ := by
  letI : Algebra S S' := RingHom.toAlgebra (Subalgebra.inclusion hle : S →+* S')
  haveI : IsScalarTower ℚ S S' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType ℚ S' := (Subalgebra.fg_iff_finiteType S').mp hfg
  haveI : Algebra.FiniteType S S' := Algebra.FiniteType.of_restrictScalars_finiteType ℚ S S'
  haveI : Algebra.FinitePresentation ℚ S := hS.finitePresentation
  haveI : Algebra.FormallySmooth ℚ S := hS.formallySmooth
  haveI : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℚ S
  have hinj : Function.Injective (algebraMap S S') := fun a b h =>
    Subtype.ext (show (a : Ω) = b from congrArg (fun w : S' => (w : Ω)) h)
  haveI : Algebra.FormallyEtale S S' := formallyEtale_of_denominators hinj fun q hq t => by
    obtain ⟨u, v, hu, hv⟩ := hden q hq t
    exact ⟨u, v, hu, Subtype.ext hv⟩
  haveI : Algebra.FormallySmooth S S' :=
    (Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.mp inferInstance).2
  exact ⟨⟨Algebra.FormallySmooth.comp ℚ S S', Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩,
    SncRes.coords_of_formallyEtale z h₁ h₂⟩
end GlobalTheory.CompanionTheory.Ar.SncRefine
