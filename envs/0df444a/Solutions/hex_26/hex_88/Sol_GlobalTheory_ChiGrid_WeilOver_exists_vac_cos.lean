-- Prove2me | solution 1 for GlobalTheory.ChiGrid.WeilOver.exists_vac_cos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:17:49.506549+00:00
-- url     : https://prove2.me/submissions/88574efc-46f7-4c00-b989-fa7b9e0d9fcf

import Mathlib
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_fa.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_HermitianOrthogonalExtensionData
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MapFinNeg
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_d1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridFirstColumnSpaceRankSignatureSelfDualStatement
import Definitions.hex_cf.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilRepresentationVacuumCosetVectorsGridStatement
import Definitions.hex_32.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilOver
import Theorems.hex_60.hex_4e.Thm_GlobalTheory_ChiGrid_WeilOver_isSBHalf_cosInd
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_52.hex_61.Thm_GlobalTheory_GridWeil_isSBHalf_cosInd
import Theorems.hex_16.hex_40.Thm_GlobalTheory_PlaceDatum_exists_isThetaAt
import Theorems.hex_18.hex_e1.Thm_GlobalTheory_PlaceDatum_idemSum_mul_self
import Theorems.hex_6d.hex_b1.Thm_GlobalTheory_PlaceDatum_infPart_idemSum
import Theorems.hex_13.hex_d5.Thm_GlobalTheory_PlaceModelSum_placeModelExistsSum
import Theorems.hex_0f.hex_14.Thm_GlobalTheory_PlaceVec_exists_isThetaAt
import Theorems.hex_01.hex_89.Thm_GlobalTheory_PlaceVec_idemSum_mul_self
import Theorems.hex_8e.hex_8c.Thm_GlobalTheory_VacuumO_vacExists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links GlobalTheory.ChiGrid
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChiGrid GlobalTheory.ChiGrid.WeilOver
open GlobalTheory.LatVac GlobalTheory.PlaceDatum GlobalTheory.PlaceModel Formalism.IndefR.Mult
variable {D : D7}
namespace GlobalTheory.ChiGrid.WeilOver
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {θ : InfFam D} (hθ : IsInfFam θ)
    {S T : HSp D} {sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ}
    {sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ} (kS : S.SigOK) (kT : T.SigOK)
    (cS : ∀ τ, IsCartanInv (gramAt D S τ) (sS τ)) (cT : ∀ τ, IsCartanInv (gramAt D T τ) (sT τ))
    {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
    (dS : IsSelfDualC S ΛS) (dT : IsSelfDualC T ΛT) {e : AE D} {P : Finset (Formalism.L2.DIV.Pl D.host.E)} (he : IsIdemSum e P)
    {𝔪 : Ideal (𝓞 D.host.E)} (h𝔪 : 𝔪 ≠ ⊥) :
    ∃ (f : WO S T → ℂ) (c : Cos ΛS ΛT 𝔪 → WO S T → ℂ), IsVacO ψ θ S T sS sT ΛS ΛT f ∧
      ∀ κ, IsThetaAt ψ (symplO S T) (heisO ψ S T) e (latO S T ΛS ΛT fun _ => True) 1 f (cosInd e κ) (c κ) := by
  obtain ⟨f, hf⟩ := GlobalTheory.VacuumO.vacExists D ψ θ hψ hθ S T sS sT kS kT cS cT ΛS ΛT dS dT
  choose c hc using fun κ : Cos ΛS ΛT 𝔪 => exists_isThetaAt hψ dS dT (idemSum_mul_self he) (infPart_idemSum he)
    (GlobalTheory.PlaceModelSum.placeModelExistsSum D ψ hψ S T ΛS ΛT dS dT P e he f hf.2.theta hf.2.lat).1
    (isSBHalf_cosInd dS.1 dT.1 (idemSum_mul_self he) (infPart_idemSum he) h𝔪 κ)
  exact ⟨f, c, hf, hc⟩
end GlobalTheory.ChiGrid.WeilOver
