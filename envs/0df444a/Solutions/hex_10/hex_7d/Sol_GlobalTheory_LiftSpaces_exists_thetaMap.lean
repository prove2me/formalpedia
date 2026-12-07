-- Prove2me | solution 1 for GlobalTheory.LiftSpaces.exists_thetaMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:20:34.224054+00:00
-- url     : https://prove2.me/submissions/3ced26b5-31ed-46bb-b4c3-9b9db8742618

import Mathlib
import Definitions.hex_16.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTupleAlt
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_57.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftHilbertModelInjectiveContainsGoodFormsStatement
import Definitions.hex_25.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGoodIntegralFormsLatticeBaseLevelStatement
import Definitions.hex_30.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftDefiniteFormsEqUnitaryFormsClassSumPairingStatement
import Definitions.hex_a0.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowestKTypeRestrictionInjectiveOnMultiplicityStatement
import Definitions.hex_49.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodFormsNonisomorphicTypePartsInfEqBotStatement
import Definitions.hex_0f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLiftSpacesOverDefiniteForms
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw
noncomputable section
namespace GlobalTheory.LiftSpaces
theorem _root_.solution {D : D7} {C : ChainReal D} (L : LiftReal D C) (i : Fin D.R.m) (μ : D.what₂.Tup)
    {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (J : X →ₗ[ℂ] (GA D (L.V i) → L.TauV i)) (hJ : ∀ x, J x ∈ L.Amt μ i) (jM : Y →ₗ[ℂ] L.AmbW i)
    (hinj : Function.Injective jM) (hrange : LinearMap.range jM = L.Wc i)
    (hres : ∀ w ∈ L.MultW i, w ∘ₗ L.embK i = 0 → w = 0) :
    ∃ th : X →ₗ[ℂ] Y, ∀ x (h : J x ∈ L.Amt μ i) (w : L.AmbW i), w ∈ L.MultW i →
      w ∘ₗ L.embK i = L.thC μ i ⟨J x, h⟩ → L.eW i ∘ₗ w ∈ L.Wc i → jM (th x) = L.eW i ∘ₗ w := by
  classical
  let W2 : Submodule ℂ (L.AmbW i) := L.MultW i ⊓ (L.Wc i).comap (LinearMap.llcomp ℂ _ _ _ (L.eW i))
  let res : W2 →ₗ[ℂ] (L.TK i →ₗ[ℂ] (GA D (L.W i) → ℂ)) := LinearMap.lcomp ℂ _ (L.embK i) ∘ₗ W2.subtype
  have hker : LinearMap.ker res = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    exact Subtype.ext (hres w.1 w.2.1 hw)
  obtain ⟨ψ, hψ⟩ := res.exists_leftInverse_of_injective hker
  let ev : W2 →ₗ[ℂ] L.Wc i :=
    ((LinearMap.llcomp ℂ _ _ _ (L.eW i)) ∘ₗ W2.subtype).codRestrict (L.Wc i) (fun w => w.2.2)
  let jinv : L.Wc i →ₗ[ℂ] Y :=
    (LinearEquiv.ofInjective jM hinj).symm.toLinearMap ∘ₗ (LinearEquiv.ofEq _ _ hrange.symm).toLinearMap
  refine ⟨jinv ∘ₗ ev ∘ₗ ψ ∘ₗ L.thC μ i ∘ₗ J.codRestrict (L.Amt μ i) hJ, ?_⟩
  intro x h w hw e hg
  have h1 : ψ (L.thC μ i ⟨J x, h⟩) = ⟨w, hw, hg⟩ := by
    rw [← e]
    exact LinearMap.congr_fun hψ ⟨w, hw, hg⟩
  have h2 : (ψ ∘ₗ L.thC μ i ∘ₗ J.codRestrict (L.Amt μ i) hJ) x = ⟨w, hw, hg⟩ := h1
  show jM ((LinearEquiv.ofInjective jM hinj).symm ((LinearEquiv.ofEq _ _ hrange.symm) (ev ((ψ ∘ₗ L.thC μ i ∘ₗ J.codRestrict (L.Amt μ i) hJ) x)))) = _
  rw [h2]
  rw [← LinearEquiv.ofInjective_apply (f := jM) (h := hinj), LinearEquiv.apply_symm_apply]
  rfl
end GlobalTheory.LiftSpaces
