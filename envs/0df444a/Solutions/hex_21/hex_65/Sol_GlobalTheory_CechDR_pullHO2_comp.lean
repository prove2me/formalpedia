-- Prove2me | solution 1 for GlobalTheory.CechDR.pullHO2_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T10:18:23.530066+00:00
-- url     : https://prove2.me/submissions/06f941a1-93b4-4c60-afba-dccae53b2140

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_bd.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StructureSheafCohomologyPullbackCompCupId
import Theorems.hex_7f.hex_b8.Thm_GlobalTheory_CechDR_cechTripleRestrictComposite_injective_cohomology_forms
import Theorems.hex_d5.hex_bc.Thm_GlobalTheory_CechDR_tri_pull_pullO
import Theorems.hex_80.hex_91.Thm_GlobalTheory_CechDR_tri_res_pullO
import Theorems.hex_b2.hex_88.Thm_GlobalTheory_CechDR_tri_res_resO
import Theorems.hex_19.hex_0d.Thm_GlobalTheory_CechDR_pairRes_pullHO2
import Theorems.hex_d8.hex_f8.Thm_GlobalTheory_CechDR_eq_pullHO2
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CechDR
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {X X' X'' : Scheme.{0}}
  {s : X ⟶ Sp R} {s' : X' ⟶ Sp R'} {s'' : X'' ⟶ Sp R''} {σ : R →+* R'} {τ : R' →+* R''}
  {ψ : X'' ⟶ X'} {φ : X' ⟶ X}
namespace GlobalTheory.CechDR
theorem _root_.solution (h : φ ≫ s = s' ≫ spMap σ) (h' : ψ ≫ s' = s'' ≫ spMap τ)
    (h'' : (ψ ≫ φ) ≫ s = s'' ≫ spMap (τ.comp σ)) (a : HO2 s) :
    pullHO2 h' (pullHO2 h a) = pullHO2 h'' a := by
  refine eq_pullHO2 h'' ((cechTripleRestrictComposite_injective_cohomology_forms ψ φ s'').2.1 ?_)
  rw [(tri_pull_pullO h h' h'').2.1, ← pairRes_pullHO2 h, (tri_res_pullO h').2.1, ← pairRes_pullHO2 h',
    (tri_res_resO ψ φ s'').2.1]
end GlobalTheory.CechDR
