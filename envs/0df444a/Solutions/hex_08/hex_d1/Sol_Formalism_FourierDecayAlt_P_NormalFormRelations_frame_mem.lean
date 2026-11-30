-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.frame_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:42:25.53714+00:00
-- url     : https://prove2.me/submissions/00ed8d64-06aa-4724-a193-3b595661624d

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_25.hex_62.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_neg
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_a0.hex_c6.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_one
import Theorems.hex_b9.hex_7f.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_SRel_ins
import Theorems.hex_16.hex_a6.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_SRel_m2
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_74.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_neg
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_8e.hex_86.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_neg
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_78.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_neg
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ}
variable [StarModule ℂ A] {S : Type} [Fintype S] [DecidableEq S]
variable {L : LevelData A r} {st : Start A} {B K : Subalgebra ℂ A} (H : NFHypA L st B K)
include H
omit [StarModule ℂ A]
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution (w : List (Letter ℂ S)) :
    (∀ Y i j, (ofWord L st w).x Y i j ∈ K) ∧ (∀ Y i j, (ofWord L st w).xi Y i j ∈ K) ∧
    (∀ i j, (ofWord L st w).c i j ∈ K) ∧ (∀ i j, (ofWord L st w).ci i j ∈ K) ∧
    ∀ Y i j, (ofWord L st w).ee Y i j ∈ B := by
  let RK := (memRel K H.starK).mat (Ix S)
  let RB := (memRel B H.starB).mat (Ix S)
  have toK : ∀ {M : SlopeTestRemainingChoices S A}, (∀ i j, M i j ∈ K) → RK.r M M := fun h => h
  have toB : ∀ {M : SlopeTestRemainingChoices S A}, (∀ i j, M i j ∈ B) → RB.r M M := fun h => h
  have KB : ∀ {M : SlopeTestRemainingChoices S A}, (∀ i j, M i j ∈ K) → RB.r M M := fun h i j => H.le (h i j)
  have ofK : ∀ {M M' : SlopeTestRemainingChoices S A}, RK.r M M' → ∀ i j, M i j ∈ K := fun h => h
  have ofB : ∀ {M M' : SlopeTestRemainingChoices S A}, RB.r M M' → ∀ i j, M i j ∈ B := fun h => h
  have tzB : RB.r (tz L) (tz L) := SRel.io (R := memRel B H.starB) (x' := L.TT • L.ζbi) (B.smul_mem H.ζbi _)
  induction w with
  | nil =>
    exact ⟨fun Y => ofK (SRel.io (R := memRel K H.starK) (x' := st.x Y) (H.x Y)),
      fun Y => ofK (SRel.io (R := memRel K H.starK) (x' := st.x Y) (H.xi Y)), ofK RK.one, ofK RK.one,
      fun Y => ofB (SRel.io (R := memRel B H.starB) (x' := st.x Y) (H.ee Y))⟩
  | cons l w ih =>
    obtain ⟨hx, hxi, hc, hci, hee⟩ := ih
    have z := RK.zero
    have o := RK.one
    have hDD : ∀ Y Ya, RB.r ((ofWord L st w).DD Y Ya) ((ofWord L st w).DD Y Ya) := fun Y Ya =>
      RB.smul _ (SRel.sub (toB (hee Y)) (toB (hee Ya)))
    by_cases hp : l.plus = true
    · simp only [ofWord, hp, if_true, FrameData.plus]
      exact ⟨fun Y => ofK (RK.mul (toK (hx Y)) (SRel.ins _ (SRel.m2 (RK.smul _ o) z z o))),
        fun Y => ofK (RK.mul (toK (hxi Y)) (SRel.ins _ (SRel.m2 (RK.smul _ o) z z o))),
        ofK (RK.mul (toK hc) (SRel.ins _ (SRel.m2 (RK.smul _ (toK (hxi _))) z z (toK (hx _))))),
        ofK (RK.mul (toK hci) (SRel.ins _ (SRel.m2 (RK.smul _ (toK (hx _))) z z (toK (hxi _))))),
        fun Y => ofB (SRel.ins _ (SRel.m2 (RB.add (SRel.sub (toB (hee Y)) (hDD _ _)) tzB) (SRel.neg (RB.smul _ RB.one))
          RB.zero (RB.mul (RB.mul (KB (hxi _)) (toB (hee Y))) (KB (hx _)))))⟩
    · simp only [ofWord, hp, FrameData.minus]
      exact ⟨fun Y => ofK (RK.mul (toK (hx Y)) (SRel.ins _ (SRel.m2 (RK.smul _ o) z z o))),
        fun Y => ofK (RK.mul (toK (hxi Y)) (SRel.ins _ (SRel.m2 (RK.smul _ o) z z o))),
        ofK (RK.mul (toK hc) (SRel.ins _ (SRel.m2 (RK.smul _ (toK (hxi _))) z z (toK (hx _))))),
        ofK (RK.mul (toK hci) (SRel.ins _ (SRel.m2 (RK.smul _ (toK (hx _))) z z (toK (hxi _))))),
        fun Y => ofB (SRel.ins _ (SRel.m2 (toB (hee Y)) RB.zero
          (SRel.neg (RB.smul _ (RB.mul (KB (hxi _)) (KB (hxi _)))))
          (RB.add (SRel.sub (RB.mul (RB.mul (KB (hxi _)) (toB (hee Y))) (KB (hx _))) (hDD _ _)) tzB)))⟩
end Formalism.FourierDecayAlt.P.NormalFormRelations
