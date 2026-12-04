-- Prove2me | solution 1 for GlobalTheory.LKDef.Regroup.regroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:19:54.027484+00:00
-- url     : https://prove2.me/submissions/540da202-1111-4980-b817-a1815179dceb

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_76.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DformRelEquivalence
import Definitions.hex_b9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatZeroFromResolutionAndGaga
import Definitions.hex_e1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BiInvariantConjugacyClassesFinite
import Definitions.hex_21.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefinitePairTermEqCentraliserOrbitSumStatement
import Definitions.hex_44.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexPrincipalCongruenceNeZero
import Theorems.hex_3b.hex_6b.Thm_GlobalTheory_LKDef_DFormPos_sim_pos
import Theorems.hex_e0.hex_4f.Thm_GlobalTheory_LKDef_Regroup_regroup_main
import Theorems.hex_90.hex_cb.Thm_GlobalTheory_T_bi_invariant_conjugacy_classes_finite
import Theorems.hex_79.hex_bd.Thm_GlobalTheory_T_definitePair_term_eq_centraliser_orbit_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
namespace GlobalTheory.LKDef.Regroup
theorem _root_.solution :
    ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p), G.a = 1 → ∀ (wt : Polynomial G.F → ℂ)
    (L : G.Level) (f : G.GAf → ℂ), IsTest (MonoidHom.id _) L.K.toSubgroup L.K.toSubgroup f →
      (∀ k ∈ L.K.toSubgroup, ∀ k' ∈ L.K.toSubgroup, ∀ g, f (k * g * k') = f g) →
    ∀ (K' : Subgroup (Gr G 1)) (f' : Gr G 1 → ℂ), IsTest (sigG G 1) (KHT p G.m G.n 1 G.Fw) K' f' →
      (∀ k ∈ K', ∀ k' ∈ K', ∀ g, f' (k * g * k') = f' g) →
      GlobalTheory.LKDef.dSumIrr G wt L.K.toSubgroup f 1 K' f' =
        ∑ᶠ q : GlobalTheory.LKDef.DFCls G, ∑ᶠ c : ConjClasses (GlobalTheory.LKCx.grp G (Quot.out q).β),
          if GlobalTheory.LKDef.RegIrr G (((Quotient.out c : GlobalTheory.LKCx.grp G (Quot.out q).β).1.1 : G.Cˣ) : G.C) then
            wt (minpoly G.F (((Quotient.out c : GlobalTheory.LKCx.grp G (Quot.out q).β).1.1 : G.Cˣ) : G.C)) *
              centSum (GlobalTheory.LKCx.toAfF G (Quot.out q).β (Quot.out q).trivAf.choose (Quot.out q).trivAf.choose_spec.choose
                  (Quot.out q).trivAf.choose_spec.choose_spec)
                (GlobalTheory.LKCx.toP1 G (Quot.out q).β) (MonoidHom.id (Gr G 1)) L.K.toSubgroup K' 1 f f' (Quotient.out c)
          else 0 :=
  GlobalTheory.LKDef.Regroup.regroup_main GlobalTheory.LKDef.DFormPos.sim_pos GlobalTheory.T.bi_invariant_conjugacy_classes_finite GlobalTheory.T.definitePair_term_eq_centraliser_orbit_sum
end GlobalTheory.LKDef.Regroup
