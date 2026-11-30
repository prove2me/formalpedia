-- Prove2me | Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
-- name    : Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T08:57:19.930808+00:00
-- url     : https://prove2.me/theorems/6b9a5f92-889f-43bc-994c-af4bcea36142
-- title:
--   Component Mean
-- statement:
--   Definitions and structural lemmas for Component Mean, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/ComponentMean.lean

import Mathlib
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_8c.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLimDeg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Formalism.MainNotions.DIV.Align Filter Topology
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.ComponentMean
open GlobalTheory.FlagPoly GlobalTheory.FlagAr
section One
variable {D : D7} (Y : ShimX D.what₂.Tau)
def realWt (u : D.what₂.Tau → Fin Y.N → ℚ) : D.what₂.Tau → Fin Y.N → ℝ := fun τ i => (u τ i : ℝ)
def slopeAt (B : ℝ) (u : D.what₂.Tau → Fin Y.N → ℝ) (c : Y.Comp) (s : ℚ) : ℝ :=
  Y.arSelfC (Y.Mbar B u s) c / (((dimY Y : ℝ) + 1) * Y.geoC (Y.Mbar B u s) c)
def IsSlope (B : ℝ) (u : D.what₂.Tau → Fin Y.N → ℝ) (sl : Y.Comp → ℝ) : Prop :=
  ∀ c, Tendsto (slopeAt Y B u c) (𝓝[>] (0 : ℚ)) (𝓝 (sl c))
open Classical in

def IsCompVol (w : Y.Comp → ℝ) : Prop :=
  (∀ c, 0 < w c) ∧ Y.vol = ∑ c, w c ∧
  ∀ (u : D.what₂.Tau → Fin Y.N → ℚ) (g : ℝ), WeightHyp Y (realWt Y u) g → ∀ c,
    Tendsto (fun s : ℚ => Y.geoC (Y.Mbar (bigB0 Y (realWt Y u) g) (realWt Y u) s) c) (𝓝[>] (0 : ℚ))
      (𝓝 (w c * flagDeg D.what₂.Tau Y.N (realWt Y u)))
def compMean (a : Y.Comp → ℝ) : ℝ := (∑ c, a c) / (Fintype.card Y.Comp : ℝ)
def errTerm (B : ℝ) (u : D.what₂.Tau → Fin Y.N → ℝ) : ℝ :=
  (Real.log (B * D.host.rdE) + |dlogL D 1|) * (∑ τ, ∑ i, |u τ i|) +
    (jS Y : ℝ) * ∑ τ, ((⨆ i, u τ i) - ⨅ i, u τ i)
def VolEq : Prop := ∃ w : Y.Comp → ℝ, IsCompVol Y w ∧ ∀ c c', w c = w c'
def SlopeMean (C : ℝ) : Prop :=
  ∀ (u : D.what₂.Tau → Fin Y.N → ℚ) (g : ℝ), WeightHyp Y (realWt Y u) g →
    ∃ sl : Y.Comp → ℝ, IsSlope Y (bigB0 Y (realWt Y u) g) (realWt Y u) sl ∧
      (∃ Φ : Pol D.what₂.Tau Y.N →ₗ[ℝ] ℝ, IsLimDeg Y (bigB0 Y (realWt Y u) g) Φ ∧
        0 < geoDeg Y (realWt Y u) ∧
        compMean Y sl = atWt Y Φ (realWt Y u) / (((dimY Y : ℝ) + 1) * geoDeg Y (realWt Y u))) ∧
      -(C * errTerm Y (bigB0 Y (realWt Y u) g) (realWt Y u)) ≤ compMean Y sl
example (B : ℝ) (u : D.what₂.Tau → Fin Y.N → ℝ) (a b : Y.Comp → ℝ) (ha : IsSlope Y B u a) (hb : IsSlope Y B u b) :
    a = b :=
  funext fun c => tendsto_nhds_unique (ha c) (hb c)
example (t : ℝ) : compMean Y (fun _ => t) = t := by
  have h : (Fintype.card Y.Comp : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [compMean, Finset.sum_const, Finset.card_univ]
end One
def CompCor (D : D7) (V : DivX D) (P : PrinLev V) (C : ℝ) : Prop :=
  ∀ (S : HS D) (κ : V.Lev), DV.HidaSetting D V S κ → LevB P κ →
    VolEq (V.shv S κ) ∧ SlopeMean (V.shv S κ) C
def CompCorF {eps : ℝ} (Fm : FamP eps) (PL : PrinLevF Fm) (C : ℝ) : Prop :=
  ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), CompCor (Fm.D x i) (Fm.X x i) (PL x hx i) C
def CompCorClosed (𝒞 : FamClass) (𝒬 : PrinLevClass) : Prop :=
  ∃ C : ℝ, Formalism.MainNotions.Closed 𝒞 (fun Fm _ => ∀ PL, 𝒬 Fm PL → CompCorF Fm PL C)
end GlobalTheory.IndefiniteRowSideFullHecke.ComponentMean


