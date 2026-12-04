-- Prove2me | Definitions.hex_38.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatSecUnitGenericFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatSecUnitGenericFibre
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T08:15:29.063316+00:00
-- url     : https://prove2.me/theorems/38a77b0b-a3c3-5450-97ac-6452ca6bed27
-- title:
--   Exists Rat Sec Unit Generic Fibre
-- statement:
--   Definitions and structural lemmas for Exists Rat Sec Unit Generic Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRatSecUnitGenericFibre.lean

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_fd.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GlobalFunctionsDvrOpen
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_ea.hex_7e.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_res_res__b0a8af1c3378
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_84.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullU_res
import Theorems.hex_1a.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_DVR_res_pullU_eq
import Theorems.hex_f0.hex_20.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GlobalFunctionsDvrOpen_opensRange_frac
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1e.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_pullU_res
import Theorems.hex_96.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_res_pullU_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GenericRatSec
open ReciprocityTheory.ChartRestriction.G.DVR (res_res' pullU_res res_pullU_eq)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
abbrev unifOn {Z : Scheme.{0}} (f : Z ⟶ Spec (.of O)) (ϖ : O) : Γ(Z, ⊤) :=
  f.appTop.hom ((Scheme.ΓSpecIso (.of O)).inv.hom ϖ)
theorem isOpenImmersion_genericι {ϖ : O} (hϖ : Irreducible ϖ) {Z : Scheme.{0}}
    (f : Z ⟶ Spec (.of O)) : IsOpenImmersion (genericι f) := by
  have := ReciprocityTheory.ChartRestriction.G.Geo.Tor.GlobalFunctionsDvrOpen.isOpenImmersion_frac hϖ
  exact inferInstanceAs (IsOpenImmersion (pullback.fst f (Spec.map _)))
theorem opensRange_genericι {ϖ : O} (hϖ : Irreducible ϖ) {Z : Scheme.{0}}
    (f : Z ⟶ Spec (.of O)) :
    haveI := isOpenImmersion_genericι hϖ f
    (genericι f).opensRange = Z.basicOpen (unifOn f ϖ) := by
  have := ReciprocityTheory.ChartRestriction.G.Geo.Tor.GlobalFunctionsDvrOpen.isOpenImmersion_frac hϖ
  change (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))))).opensRange = _
  rw [Scheme.Hom.opensRange_pullbackFst,
    ReciprocityTheory.ChartRestriction.G.Geo.Tor.GlobalFunctionsDvrOpen.opensRange_frac hϖ, Scheme.preimage_basicOpen_top]
section Main
variable {ϖ : O} {Z : Scheme.{0}} (f : Z ⟶ Spec (.of O))
omit [IsDomain O] [IsDiscreteValuationRing O] in

theorem preimage_le (D : LB Z) (i : D.ι) (W : Z.Opens) (hW : W ≤ D.U i) :
    genericι f ⁻¹ᵁ W ≤ (D.pull (genericι f)).U (fun _ => i) :=
  fun _ hy => Set.mem_iInter.2 fun _ => hW hy
variable (hϖ : Irreducible ϖ)
include hϖ
theorem exists_pre (W : Z.Opens) (hW : W ≤ Z.basicOpen (unifOn f ϖ))
    (u : Γ(genericFibre f, genericι f ⁻¹ᵁ W)ˣ) : ∃ a : Γ(Z, W)ˣ, pullU (genericι f) W a = u := by
  haveI := isOpenImmersion_genericι hϖ f
  haveI := Scheme.Hom.isIso_app (genericι f) W (hW.trans (opensRange_genericι hϖ f).ge)
  let e := RingEquiv.ofBijective ((genericι f).app W).hom (ConcreteCategory.bijective_of_isIso _)
  refine ⟨Units.map e.symm.toMonoidHom u, Units.ext ?_⟩
  show ((genericι f).app W).hom (e.symm u) = u
  exact e.apply_symm_apply _
def locU (D : LB Z) (sig : (D.pull (genericι f)).Gen) (i : D.ι) :
    Γ(Z, D.U i ⊓ Z.basicOpen (unifOn f ϖ))ˣ :=
  (exists_pre f hϖ _ inf_le_right
    (res (preimage_le f D i _ inf_le_left) (sig.s (fun _ => i)))).choose
variable [IsIntegral Z]
open Classical in

def tau (D : LB Z) (sig : (D.pull (genericι f)).Gen) (i : D.ι) : Z.functionFieldˣ :=
  if h : genericPoint Z ∈ D.U i ⊓ Z.basicOpen (unifOn f ϖ) then
    Units.map (fnOf _ h).toMonoidHom (locU f hϖ D sig i) else 1
end Main
section Pow
variable {ϖ : O} {Z : Scheme.{0}} (f : Z ⟶ Spec (.of O)) (hϖ : Irreducible ϖ)
include hϖ
end Pow
end GlobalTheory.GenericRatSec


