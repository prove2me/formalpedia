-- Prove2me | solution 1 for Formalism.MainNotions.AbsolutelyIrreducibleSpan.auxiliary_prime_eq_least_of_size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:55:42.101782+00:00
-- url     : https://prove2.me/submissions/4849019e-63c0-4ad0-9ccc-cb86edd8597d

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Definitions.hex_e4.hex_9d.Def_Formalism_HermitianLattices_StatementMaj
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Theorems.hex_55.hex_d1.Thm_Formalism_MainNotions_AbsolutelyIrreducibleSpan_auxiliary_prime_eq_least

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open Formalism Formalism.MainNotions Formalism.MainNotions.AbsolutelyIrreducibleSpan
open Formalism.BasicNotions
attribute [instance] Lev.nEE Lev.iEE Lev.fEE
open Formalism.BasicNotions.TH (Ix Mat ProvA)
attribute [instance] ThetaTh.aAF ThetaTh.mAF
attribute [instance] LocV.finDat LocV.aPD LocV.mPD LocV.aMS LocV.mMS
variable (D : D7) {V : Lev D} {A : AmbForm D V.S}
namespace Formalism.MainNotions.AbsolutelyIrreducibleSpan
theorem _root_.solution {L : SizeData₂ D} {X : LocV D V A} {K : Consts} (h : HypSz D L X K)
    (hC : K.Cp < (D.host.QS : ℝ) * (D.host.q : ℝ)) :
    q0 D = sInf {p : ℕ | p.Prime ∧ p % (rPr D * LevelStarExponents.condE D) = 1} := by
  unfold HypSz at h
  obtain ⟨-, -, -, -, -, -, -, -, -, ⟨-, hN⟩, -⟩ := h
  apply auxiliary_prime_eq_least D
  have hd : (0 : ℝ) < (D.host.d : ℝ) := by
    exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) D.host.qd_big.2
  have hlt : (Ideal.absNorm D.host.ccK : ℝ) < (LevelStarExponents.condE D : ℝ) := by
    unfold LevelStarExponents.condE
    push_cast
    calc (Ideal.absNorm D.host.ccK : ℝ) ≤ K.Cp * (D.host.d : ℝ) := hN
      _ < (D.host.QS : ℝ) * (D.host.q : ℝ) * (D.host.d : ℝ) := mul_lt_mul_of_pos_right hC hd
  exact_mod_cast hlt
end Formalism.MainNotions.AbsolutelyIrreducibleSpan
