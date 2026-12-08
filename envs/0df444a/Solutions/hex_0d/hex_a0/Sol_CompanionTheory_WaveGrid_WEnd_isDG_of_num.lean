-- Prove2me | solution 1 for CompanionTheory.WaveGrid.WEnd.isDG_of_num
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:07:30.145757+00:00
-- url     : https://prove2.me/submissions/3c28f339-6ded-4388-abbc-6c66a949dea3

import Definitions.hex_1f.hex_ba.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_WaveBallEstimateWeightedDualAlt
import Definitions.hex_25.hex_d7.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_PowFourLeRpowNineHalves
import Definitions.hex_14.hex_ae.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_NumericalFamilyShapeGaps
import Definitions.hex_d6.hex_70.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_WaveInputsOfHypothesesGlobal
import Theorems.hex_6e.hex_b8.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_trans
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_c5.hex_7d.Thm_Formalism_FourierDecayAlt_P_TLA_W4_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.WEnd
open Formalism.FourierDecayAlt BranchingSupport
namespace CompanionTheory.WaveGrid.WEnd
theorem _root_.solution {k r : ℕ} {lam : Fin (2 * r + k + 1) → ℝ} {u : ℕ → ℝ} {b bv ga h : ℝ} {q0 : ℕ} {R : Rep k r}
    (hN : Num k r lam u b bv ga h q0) {ν : Fin (2 * r + k + 1) → ℤ} (hν : n1 ν ≤ q0)
    (hR : R.IsDS (PI.BesselPeriodGGP.eps48 k r) fun a => lam a + (ν a : ℝ)) :
    R.IsDG (PI.BesselPeriodGGP.eps48 k r) fun a => lam a + (ν a : ℝ) := by
  obtain ⟨hc, hds⟩ := hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hgap, hok, -, h2, -⟩ := hN
  refine ⟨hc, hds, h / 4, ?_, hok⟩
  intro a c hac
  show h / 4 ≤ |(lam a + (ν a : ℝ)) - (lam c + (ν c : ℝ))|
  have hab : ∀ x : Fin (2 * r + k + 1), |((ν x : ℤ) : ℝ)| ≤ q0 := by
    intro x
    have h1 : (ν x).natAbs ≤ ∑ i, (ν i).natAbs :=
      Finset.single_le_sum (f := fun i => (ν i).natAbs) (fun i _ => Nat.zero_le _) (Finset.mem_univ x)
    have h3 : ((ν x).natAbs : ℝ) ≤ q0 := by exact_mod_cast h1.trans hν
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast h3
  have hg := hgap a c hac
  have hq : (0 : ℝ) ≤ q0 := Nat.cast_nonneg _
  have e1 := le_abs_self ((lam a + (ν a : ℝ)) - (lam c + (ν c : ℝ)))
  have e2 := neg_abs_le ((lam a + (ν a : ℝ)) - (lam c + (ν c : ℝ)))
  have e3 := le_abs_self ((ν a : ℤ) : ℝ)
  have e4 := neg_abs_le ((ν a : ℤ) : ℝ)
  have e5 := le_abs_self ((ν c : ℤ) : ℝ)
  have e6 := neg_abs_le ((ν c : ℤ) : ℝ)
  have key : |lam a - lam c| ≤ |(lam a + (ν a : ℝ)) - (lam c + (ν c : ℝ))| + |((ν a : ℤ) : ℝ)| + |((ν c : ℤ) : ℝ)| :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  linarith [hab a, hab c]
end CompanionTheory.WaveGrid.WEnd
