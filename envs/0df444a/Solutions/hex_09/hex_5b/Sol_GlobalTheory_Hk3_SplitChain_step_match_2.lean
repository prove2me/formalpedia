-- Prove2me | solution 2 for GlobalTheory.Hk3.SplitChain.step_match
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T06:39:35.42488+00:00
-- url     : https://prove2.me/submissions/27f0313d-64d7-49b1-ae74-1984ef0cdc43

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_c7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardKerSubspacesAndHeckePolyOfConvolution
import Definitions.hex_77.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeterssonFormProportionalClassSumAllLevelsStatement
import Definitions.hex_3f.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesPropertiesStatement
import Definitions.hex_4c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaVacuaMatchingConjugatePrimeStatement
import Definitions.hex_bf.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaVacuumHeckeIdentitySplitPlaceStatement
import Definitions.hex_82.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplittingCharactersUnramifiedOffLevelsStatement
import Definitions.hex_fb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryGroupCharacterOfHeckeChar
import Definitions.hex_d8.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaAtOfIsEtaConj
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_22.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitPrimeHeckeTransferCompositeLift
import Theorems.hex_bc.hex_dd.Thm_GlobalTheory_Hk3_SplitChain_dualC_dualC
import Theorems.hex_76.hex_21.Thm_GlobalTheory_Hk3_SplitChain_match_sum
import Theorems.hex_51.hex_25.Thm_GlobalTheory_Hk3_SplitChain_splitC_sum
import Theorems.hex_e6.hex_24.Thm_GlobalTheory_Hk3_SplitChain_dualC_splitC
import Theorems.hex_e7.hex_49.Thm_GlobalTheory_Hk3_SplitChain_absNorm_conjPl
import Theorems.hex_a6.hex_ef.Thm_Formalism_DivisionValues_ValuationRepresentative_conjPl_conjPl
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_4d.hex_23.Thm_GlobalTheory_Hk3_SplitMatch_dualC_splitC
import Theorems.hex_00.hex_0b.Thm_GlobalTheory_SphConj_conjPl_conjPl
import Theorems.hex_43.hex_25.Thm_GlobalTheory_T_thetaVacua_matching_conjugatePrime
import Theorems.hex_07.hex_21.Thm_GlobalTheory_T_thetaVacuum_heckeIdentity_splitPlace
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.SplitChain
open Formalism.L2.Col (heckePolyOf blockPoly gaussBin)
variable {D : D7}
namespace GlobalTheory.Hk3.SplitChain
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {χS χT : (AE D)ˣ →* Circle}
    {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} {P : Pl D.host.E} (hW : IsWeilDatumO ψ S T χS χT om)
    (hP : conjPl P ≠ P) (u : UnrPl P χS ∧ UnrPl P χT) (u' : UnrPl (conjPl P) χS ∧ UnrPl (conjPl P) χT)
    {e : AE D} {ϖ : 𝓞 D.host.E} {x : (AE D)ˣ} {t n n' : ℕ} (he : Formalism.L2.NTheta.IsIdemAt e (conjPl P))
    (h1 : ϖ ∈ (conjPl P).asIdeal) (h2 : ϖ ∉ (conjPl P).asIdeal ^ 2) (hx : (x : AE D) = e * incA D (ϖ : D.host.E) + (1 - e))
    (hS : S.rank = n) (hT : T.rank = n') (hr : n' = n + t) {q : ℕ} (hq : q = Ideal.absNorm P.asIdeal) {ν s : ℂ}
    (hν : ν = ((χS x : ℂ) * (Real.sqrt q : ℂ) ^ n)⁻¹) (hs : s = ν * ((χT x : ℂ) * (Real.sqrt q : ℂ) ^ n')) (w : ℕ → ℂ) :
    Match ψ om P (splitC n fun i => ∑ l ∈ Finset.range (n' + 1), w l * stepMat q n t ν s l i) (dualC (splitC n' w)) := by
  subst hS hT
  rw [← absNorm_conjPl] at hq
  have hP' : conjPl (conjPl P) ≠ conjPl P := by rw [Formalism.DivisionValues.ValuationRepresentative.conjPl_conjPl]; exact hP.symm
  have hv := (GlobalTheory.T.thetaVacuum_heckeIdentity_splitPlace ψ S T χS χT om P hW hP u.1 u.2).1
  have hm := ((GlobalTheory.T.thetaVacuum_heckeIdentity_splitPlace ψ S T χS χT om (conjPl P) hW hP' u'.1 u'.2).2 e ϖ x t he h1 h2 hx).1 hr
  rw [splitC_sum, dualC_splitC]
  refine match_sum _ _ _ _ fun l hl => ?_
  have h3 := (((GlobalTheory.T.thetaVacua_matching_conjugatePrime ψ S T χS χT om P hW).2 hv).2 _ _).1 (hm l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)))
  rw [dualC_dualC, ← hq, ← hν] at h3
  convert h3 using 2
  funext j
  unfold stepMat
  split_ifs with hj
  · rw [hs, mul_pow ν, ← mul_assoc, mul_assoc _ (ν ^ (l - j)), ← pow_add, Nat.sub_add_cancel hj]
  · rfl
end GlobalTheory.Hk3.SplitChain
