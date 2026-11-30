-- Prove2me | solution 1 for Formalism.MainNotions.ZetaZeroFreeRegion.Br.topExcess_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:26:32.07764+00:00
-- url     : https://prove2.me/submissions/5c438c7f-5a39-4c9e-abc3-d906456b832e

import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_c1.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_ZetaZeroFreeRegion
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_be.hex_ca.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_a0.hex_41.Def_Development_AutomorphicArithmetic_ConductorsKronecker_kronecker
import Definitions.hex_d8.hex_0b.Def_Development_AutomorphicArithmetic_ConductorsKronecker_RecSurj
import Definitions.hex_ee.hex_30.Def_Development_AutomorphicArithmetic_ConductorsKronecker_InertiaD
import Definitions.hex_c9.hex_1d.Def_Development_AutomorphicArithmetic_ConductorsKronecker_ChCond
import Definitions.hex_e5.hex_5a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_IsInertIff
import Definitions.hex_88.hex_cb.Def_Development_AutomorphicArithmetic_PrimitiveCosets_hostFactsS
import Definitions.hex_66.hex_ea.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_ChBalance
import Definitions.hex_c7.hex_8a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_CostPropositionBasicBound
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_66.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_RamificationTwoAndConjugationAtQAndD
import Theorems.hex_0e.hex_69.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_ASK_eq
import Theorems.hex_60.hex_18.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_card_HA
import Theorems.hex_9e.hex_13.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_MAIN_eq
import Theorems.hex_40.hex_56.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_tHe_apply
import Theorems.hex_c2.hex_36.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_lift_mem
import Theorems.hex_22.hex_43.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_sum_lifts
import Theorems.hex_8c.hex_29.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_MAIN_re
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_bf.hex_0e.Thm_P2M_UpperTheory_Comparison__hostFactsS_fb5313d5199c
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField
import Theorems.hex_ca.hex_80.Thm_UpperTheory_GL_kronecker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ZetaZeroFreeRegion Formalism.MainNotions.ZetaZeroFreeRegion.Br
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions Formalism.LFunctionChainParameters Finset
open scoped Pointwise ComplexConjugate
open Classical
variable (D : D7)
namespace Formalism.MainNotions.ZetaZeroFreeRegion.Br
theorem _root_.solution (a : HH D → ℤ) (w : HH D → ℕ → D.R.GG → ℝ) (N : ℕ)
    (hw : ∀ u0, ∀ j ∈ SizeData₂.lifts D, ∀ ρ ∈ D.R.Psi, 0 < w u0 j ρ)
    (hN : ∀ u0, ∀ j ∈ SizeData₂.lifts D, ∀ t, ∀ ρ ∈ D.R.Psi, (a t : ℝ) / w u0 j ρ ≤ N) :
    ThickSetMeanBounds.topExcess (AD D) N (ell D) (TTm D) (aM D a) (wMM D w) =
      (1 : ℝ) / D.R.n * ∑ u0 : HH D, ASKtot D a (w u0) -
        (1 : ℝ) / D.R.n * ∑ u0 : HH D, MAINtot D a (w u0) := by
  unfold ThickSetMeanBounds.topExcess
  have hc : (Fintype.card D.R.A : ℝ) = (D.R.n : ℝ) := by rw [card_HA]
  rw [hc, ← mul_sub, ← Finset.sum_sub_distrib, ← Equiv.sum_comp (tHe D)]
  congr 1
  refine Finset.sum_congr rfl (fun u0 _ => ?_)
  unfold TTm ASKtot MAINtot
  rw [Finset.sum_map, ← Finset.sum_sub_distrib, Finset.sum_comm]
  unfold SizeData₂.lifts
  rw [← sum_lifts D.R.m (fun j => ∑ t ∈ D.host.TT, ASKjt D (a t) (w u0 j) (D.R.tau1 t) -
    ∑ t ∈ D.host.TT, (a t : ℝ) * (Real.log (a t) - 1 -
      Real.eulerMascheroniConstant + (Lp D (chC D)).re -
      (1 : ℝ) / D.R.f * ∑ ρ ∈ PhiF D, Real.log (w u0 j ρ)))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  have e1 : aM D a ((tHe D).toEmbedding t) = (a t : ℝ) := by
    unfold aM; rw [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
  have e2 : wMM D w (tHe D u0) j = wM D (w u0 (j + 1)) := by
    unfold wMM; rw [Equiv.symm_apply_apply]
  rw [e1, e2, MAIN_eq, MAIN_re, Equiv.coe_toEmbedding, tHe_apply,
    ← ASK_eq D (a t) (w u0 (j + 1)) (hw u0 _ (lift_mem D j)) N
      (fun ρ hρ => hN u0 _ (lift_mem D j) t ρ hρ) t]
end Formalism.MainNotions.ZetaZeroFreeRegion.Br
