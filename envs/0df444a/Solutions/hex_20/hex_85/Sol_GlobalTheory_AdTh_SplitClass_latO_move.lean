-- Prove2me | solution 1 for GlobalTheory.AdTh.SplitClass.latO_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:58:37.254475+00:00
-- url     : https://prove2.me/submissions/20c7bbd9-314f-45e4-8a4c-e0851a9b28eb

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_27.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumSplitPlaceReadsThetaClassicallyStatement
import Definitions.hex_13.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicVacuumReadsMultipleClassicalVacuumStatement
import Definitions.hex_92.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjAGphiEqSum
import Definitions.hex_6c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaReadingLinearInjectiveAtOrthonormalFrame
import Definitions.hex_bb.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenMapTranspose
import Definitions.hex_85.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualCHLat
import Definitions.hex_6b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjProjOfGood
import Definitions.hex_b4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_6f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationSplitSupportProjectsVacuum
import Theorems.hex_dd.hex_fb.Thm_GlobalTheory_AdTh_SplitClass_move_hat
import Theorems.hex_14.hex_21.Thm_GlobalTheory_AdelicLatMove_actO_actO_inv
import Theorems.hex_ff.hex_fb.Thm_GlobalTheory_MovedLat_actO_mem
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.SplitClass
open GlobalTheory.AdLat Formalism.IndefR
variable {D : D7}
namespace GlobalTheory.AdTh.SplitClass
theorem _root_.solution (V W : HSp D) (ΛW : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E)) (k g' : GA D V) (u : WO V W) :
    u ∈ (latO V W (Bridge.hLat V (FWT.fin V (k * g')) : Set (Fin V.rank → D.host.E))
        (ΛW : Set (Fin W.rank → D.host.E)) fun _ => True) ↔
      ∃ u₀ ∈ (latO V W (Bridge.hLat V (FWT.fin V g') : Set (Fin V.rank → D.host.E))
        (ΛW : Set (Fin W.rank → D.host.E)) fun _ => True), u = actO V W k 1 u₀ := by
  have hW : ∀ z ∈ hat D.host.F (ΛW : Set (Fin W.rank → D.host.E)),
      (finHom W 1).1 *ᵥ z ∈ hat D.host.F (ΛW : Set (Fin W.rank → D.host.E)) := fun z hz => by
    rwa [map_one, Units.val_one, Matrix.one_mulVec]
  constructor
  · intro hu
    have h := move_hat V g' (k * g')
    rw [_root_.mul_inv_rev, mul_inv_cancel_left] at h
    exact ⟨_, MovedLat.actO_mem V W k⁻¹ 1⁻¹ _ _ _ _ h (by rwa [inv_one]) u hu,
      (AdelicLatMove.actO_actO_inv V W k 1 u).symm⟩
  · rintro ⟨u₀, hu, rfl⟩
    have h := move_hat V (k * g') g'
    rw [mul_inv_cancel_right] at h
    exact MovedLat.actO_mem V W k 1 _ _ _ _ h hW u₀ hu
end GlobalTheory.AdTh.SplitClass
