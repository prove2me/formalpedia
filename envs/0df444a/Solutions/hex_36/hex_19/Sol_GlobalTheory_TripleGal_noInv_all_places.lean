-- Prove2me | solution 1 for GlobalTheory.TripleGal.noInv_all_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:22:49.776364+00:00
-- url     : https://prove2.me/submissions/af6d8080-256a-4224-a860-35a08b5a1b7f

import Mathlib
import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_35.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FirstAdmissibilityAtOfPartsStatement
import Definitions.hex_06.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Adm8AtOfUnramifiedHeckeStatement
import Definitions.hex_3f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobDualOfAttachedStatement
import Definitions.hex_23.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HkFrobOfAttachedStatement
import Definitions.hex_f3.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeOfAttachedStatement
import Definitions.hex_25.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpsGoodOfAttachedStatement
import Definitions.hex_8a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PureOfAttachedStatement
import Definitions.hex_80.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedOfAttachedStatement
import Definitions.hex_fa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjDualCharpolyOfSplitFrobeniusDenseStatement
import Definitions.hex_57.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugateNegativeJumpCountOfGoodHodgeJumpsStatement
import Definitions.hex_85.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoInvAtTypePrimesStatement
import Definitions.hex_9c.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoDecompositionInvariantsAboveLOfNoHodgeJumpStatement
import Definitions.hex_f9.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoInvTateDualStatement
import Definitions.hex_71.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoDecompositionInvariantsAuxiliaryPrimeStatement
import Definitions.hex_53.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoHodgeJumpOfGoodJumpMultisetStatement
import Definitions.hex_bb.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoInvAwayOfPureStatement
import Definitions.hex_86.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelfDualLatticeOfConjDualCharpolyStatement
import Definitions.hex_73.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisHypothesesOfAttached
import Theorems.hex_e5.hex_b5.Thm_GlobalTheory_T_hodge_of_attached
import Theorems.hex_6a.hex_26.Thm_GlobalTheory_T_noDecompositionInvariants_aboveL_of_noHodgeJump
import Theorems.hex_f7.hex_70.Thm_GlobalTheory_T_noDecompositionInvariants_auxiliaryPrime
import Theorems.hex_36.hex_48.Thm_GlobalTheory_T_noInv_at_type_primes
import Theorems.hex_be.hex_a3.Thm_GlobalTheory_T_noInv_away_of_pure
import Theorems.hex_ef.hex_80.Thm_GlobalTheory_T_noInv_tateDual_of_hodge_of_noJump
import Theorems.hex_b4.hex_9b.Thm_GlobalTheory_T_pure_of_attached
import Theorems.hex_6b.hex_46.Thm_GlobalTheory_T_unramified_of_attached


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TripleGal Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.TripleGal
namespace GlobalTheory.TripleGal
theorem _root_.solution (D : D7) (bkP : BlochKatoReduction.BK D) (i : D.ntw.Tw) (s : D.ntw.Sig i)
    (hT : ∃ AI, Nonempty (LocTied (D.ntw.l i) (D.loc (D.ntw.l i)) AI)) (h2 : ValuationStabilityAtRing D.ntw i s)
    (hA : TripleAtt D.naut bkP i s) (hJ : NoJump bkP i s) (v : HeightOneSpectrum (𝓞 D.host.E)) :
    NoInv i (Tmat i s) v ∧ NoInv i (Tdual i s) v := by
  by_cases hl : v ∈ placesOver D.host.E (D.ntw.l i)
  · exact ⟨GlobalTheory.T.noDecompositionInvariants_aboveL_of_noHodgeJump D bkP i s hJ v hl, GlobalTheory.T.noInv_tateDual_of_hodge_of_noJump D bkP i s hT (GlobalTheory.T.hodge_of_attached D bkP i s hA) hJ v hl⟩
  by_cases hS : v ∈ Spl (X := D.ntw) i
  · rcases hS.1 with hg | hp
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hg
      exact GlobalTheory.T.noInv_at_type_primes D i s h2 k (fun e => hl (e ▸ hk)) v hk
    · exact GlobalTheory.T.noDecompositionInvariants_auxiliaryPrime D i s (GlobalTheory.T.unramified_of_attached D bkP i s hA) v (Finset.mem_coe.1 hp)
  · obtain ⟨ι, hι⟩ := GlobalTheory.T.pure_of_attached D bkP i s hA
    exact GlobalTheory.T.noInv_away_of_pure D i s ι hι v hl hS
end GlobalTheory.TripleGal
