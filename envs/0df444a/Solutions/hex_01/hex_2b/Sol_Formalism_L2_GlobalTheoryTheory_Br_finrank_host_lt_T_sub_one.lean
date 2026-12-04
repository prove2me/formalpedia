-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.finrank_host_lt_T_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:12:56.489108+00:00
-- url     : https://prove2.me/submissions/a1017989-ea50-4fc0-bffb-6ad9d7b6a7fb

import Definitions.hex_3d.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClassInjectiveOfDegree
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_ae.hex_6a.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClassInjectiveOfSelfDual
import Theorems.hex_9e.hex_2f.Thm_Formalism_L2_GlobalTheoryTheory_Br_T_sub_one_ge
import Theorems.hex_6b.hex_cb.Thm_Formalism_FrobeniusOrbits_Galois_finrank_cmField
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_cc.hex_c9.Thm_Formalism_FrobeniusOrbits_finrank_cmField
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_fe.hex_96.Thm_Formalism_HC_Frame_natCard_GG
import Theorems.hex_ba.hex_17.Thm_Formalism_HC_HostAx_finrank_cmField
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e2.hex_ed.Thm_Formalism_MainNotions_product_first_zeroth_parts_FreeT_key
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions NumberField
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution (D : D7) (u : D.what₂.Word) : Module.finrank ℚ D.host.E < (D.mem u).A.T - 1 := by
  have hf : Module.finrank ℚ D.host.E = 4 * D.R.ord := D.host.finrank_cmField
  have h := T_sub_one_ge D u
  have hq : 2 ≤ D.host.q := by have := D.host.qd_big.1; omega
  have hd : 2 ≤ D.host.d := by have := D.host.qd_big.2; omega
  have hg0 := (D.host.g_prime 0).two_le
  have hg1 := (D.host.g_prime 1).two_le
  have hgg : 4 ≤ D.host.g 0 * D.host.g 1 := by nlinarith
  have hgg2 : 16 ≤ (D.host.g 0 * D.host.g 1) ^ 2 := by nlinarith
  have hQ : 0 < D.host.QS := D.host.QS_pos
  have hN : 0 < D.host.QS * D.host.q * D.host.d := by positivity
  haveI : NeZero (D.host.QS * D.host.q * D.host.d) := ⟨hN.ne'⟩
  have hcard : Nat.card D.R.GG ≤ Nat.card (ZMod (D.host.QS * D.host.q * D.host.d))ˣ :=
    Nat.card_le_card_of_surjective _ D.host.der.art_surj
  have hGG : Nat.card D.R.GG = 4 * D.R.ord := D.R.natCard_GG
  have hphi : Nat.card (ZMod (D.host.QS * D.host.q * D.host.d))ˣ ≤ D.host.QS * D.host.q * D.host.d := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    exact Nat.totient_le _
  have key : D.host.QS * D.host.q * D.host.d < D.host.QS * D.host.q * D.host.d * (D.host.g 0 * D.host.g 1) ^ 2 := by
    nlinarith
  omega
end Formalism.L2.GlobalTheoryTheory.Br
