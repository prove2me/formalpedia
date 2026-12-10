-- Prove2me | Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T12:32:52.415476+00:00
-- url     : https://prove2.me/theorems/4f7942f4-86e5-5139-b2bf-486e889ea2e7
-- title:
--   Quo Iff
-- statement:
--   Definitions and structural lemmas for Quo Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/QuoIff.lean

import Mathlib
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Theorems.hex_8a.hex_06.Thm_Formalism_FourierDecayAlt_P_A6x7_big
import Theorems.hex_65.hex_67.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_up
import Theorems.hex_ac.hex_17.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_split
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_68.hex_88.Thm_Formalism_G0_AllButLESmithP_up
import Theorems.hex_8d.hex_b8.Thm_Formalism_GrowthSums_KapPrime_u1
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_2c.hex_4f.Thm_Formalism_IndefR_CxPass_LevelOperators_Hyp_up
import Theorems.hex_c3.hex_73.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Pieri_up
import Theorems.hex_c9.hex_d0.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_SpanImageLemmas_split
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up
import Theorems.hex_68.hex_a6.Thm_Formalism_MainNotions_LemmaBAlt_B2_Dat_low
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_46.hex_4c.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_CoefExt_split
import Theorems.hex_e2.hex_67.Thm_Formalism_NG_QuotientPowerLengths_split
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_af.hex_8e.Thm_GlobalTheory_EX_HostVal_split
import Theorems.hex_17.hex_4b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_StandardFourierShortSpan_StdFourier_unit
import Theorems.hex_1a.hex_16.Thm_GlobalTheory_TateIsoFieldExt_up
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_25.hex_85.Thm_PI_PoincareSeriesInner_W_split
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_db.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_split
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_1e.hex_15.Thm_ReciprocityTheory_L2DbarEstimates_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop
namespace GlobalTheory.CovTop
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Y0 : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y0 cX} {Csz : ℝ} (p : PtAt ex Csz) (i : Fin D.R.m)
structure HostNum (D : D7) (L : SizeData₂ D) (PP A M : ℝ) : Prop where
  big : M ≤ L.sc.L ∧ 10 ≤ L.sc.L ∧ L.sc.L ≤ L.sc.x ∧ 1 ≤ Real.log (Real.log L.sc.x)
  f8 : 8 ≤ D.R.f
  deg : Module.finrank ℚ D.host.E = 2 * D.R.f
  logfr : Real.log ((D.R.f : ℝ) * D.R.r) ≤ L.sc.L ∧ Real.log (D.R.nV : ℝ) ≤ L.sc.L
  logg : ∀ k, Real.log (D.host.g k : ℝ) ≤ 9 * L.sc.L + 1
  disc : Real.log |(discr D.host.E : ℝ)| ≤ 4 * D.R.f * L.sc.L
  logd : Real.log (D.host.d : ℝ) ≤ L.sc.L
  split : 5 ≤ D.host.splitBound
  cop : Nat.Coprime 15 (D.host.g 0 * D.host.g 1)
  ppLow : zBase L ^ 12 ≤ PP
  poly : 1 ≤ A ∧ PP ≤ L.sc.x ^ A ∧ (D.R.f : ℝ) * D.R.r * D.R.nV * L.sc.L ≤ L.sc.x ^ A
  room : (L.sc.x ^ A) ^ M ≤ L.sc.b
  low : Real.sqrt L.sc.b ≤ L.sc.w'' D.R.n
def wtsAt (PP : ℝ) (h0 : ℤ) (S eta : ℝ) (u1 : Weight (dat p i)) :
    GlobalTheory.MeanTop.Wts (Psi p.T.Q.H) ((dat p i).p + (dat p i).q) :=
  { kc := D.R.k - 1, p := (dat p i).p, T := lenT p i PP, Dd := dimFlag (dat p i), c0 := cZero D ((i : ℕ) + 1), h0 := h0, S := S,
    eta := eta, b := 4 * L.sc.b, w := fun τ => (anchor (dat p i) (wtA (p.κ i)) (p.κ i).n (D.R.k - 1) τ : ℝ), u := uW p i, u1 := u1 }
structure WtNum (PP : ℝ) : Prop where
  sig : (dat p i).p = (D.R.sigW ((i : ℕ) + 1)).1 ∧ (dat p i).q = (D.R.sigW ((i : ℕ) + 1)).2 ∧ (dat p i).p + (dat p i).q = D.R.r
  card : Nat.card (Psi p.T.Q.H) = D.R.f
  dim : dimFlag (dat p i) = D.R.f * D.R.r.choose 2
  cols : (p.κ i).n = D.R.nV
  dom : Dom (wtA (p.κ i)) (p.κ i).n
  unit : unitE p = (D.R.f : ℝ) * D.R.m * L.sc.b * L.sc.L * Real.log (Real.log L.sc.x)
  om : |(ofRecord D L p.Del p.h0).logOm| ≤ 3 * L.sc.L
  up : ∀ τ k, |(laOf (dat p i) (wtA (p.κ i)) (p.κ i).n τ k : ℝ)| ≤ 4 * L.sc.b
  low : ∀ τ, L.sc.w'' D.R.n ≤ 2 * (anchor (dat p i) (wtA (p.κ i)) (p.κ i).n (D.R.k - 1) τ : ℝ)
  what₂ : PP ^ 2 * D.R.r * D.R.m * D.R.k * (dimFlag (dat p i) : ℝ) ^ 3 ≤ L.sc.b ∧
    PP * lenT p i PP * (dimFlag (dat p i) : ℝ) ^ 2 * L.sc.L ≤ L.sc.b
  hyp : (i : ℕ) + 1 < D.R.m → ∃ (h0 : ℤ) (S eta : ℝ), 0 ≤ S ∧ 0 ≤ eta ∧ PP * (S + eta) ≤ 100 * L.sc.w'' D.R.n ∧
    4 * (lenT p i PP : ℤ) ^ 2 ≤ h0 ∧
    PP * lenT p i PP * D.R.r * (D.R.f : ℝ) ^ 2 * (D.R.m : ℝ) ^ 2 * D.R.k * dimFlag (dat p i) ≤ h0 ∧
    ∀ u1, (wtsAt p i PP h0 S eta u1).Hyp
def HostN (M : ℝ) : Prop := Lifts fun Fm x _ ι _ _ PP A => HostNum (Fm.D x ι) (Fm.L x ι) PP A M
def WtN : Prop := Lifts fun _ _ _ _ p i PP _ => WtNum p i PP
end GlobalTheory.CovTop
end


