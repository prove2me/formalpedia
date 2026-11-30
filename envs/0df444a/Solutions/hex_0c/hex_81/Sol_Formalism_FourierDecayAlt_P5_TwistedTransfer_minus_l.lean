-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.TwistedTransfer.minus_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:35:55.028261+00:00
-- url     : https://prove2.me/submissions/b8c78a66-a090-460a-b0c1-d224e0bbf506

import Definitions.hex_af.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockTwist
import Definitions.hex_63.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsCombineMk
import Theorems.hex_60.hex_49.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_ins_combine_mk
import Theorems.hex_33.hex_ba.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_tw_ins_mk
import Theorems.hex_39.hex_f2.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_io_commute_xi
import Theorems.hex_a9.hex_2a.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_cj_kapL_DD
import Theorems.hex_ef.hex_ee.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_tw_xi_l_x
import Theorems.hex_6c.hex_6f.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_io_l0_add_kapL_eq
import Theorems.hex_4c.hex_36.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_WaveHyp_kap
import Theorems.hex_e6.hex_15.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_WaveHyp_tz
import Theorems.hex_39.hex_0a.Thm_Formalism_FourierDecayAlt_P5_pr_add_fst
import Theorems.hex_fc.hex_b0.Thm_Formalism_FourierDecayAlt_P5_pr_add_snd
import Theorems.hex_8d.hex_2d.Thm_Formalism_FourierDecayAlt_P5_pr_alg_fst
import Theorems.hex_ad.hex_f7.Thm_Formalism_FourierDecayAlt_P5_pr_alg_snd
import Theorems.hex_a6.hex_6c.Thm_Formalism_FourierDecayAlt_P5_pr_mul_fst
import Theorems.hex_be.hex_21.Thm_Formalism_FourierDecayAlt_P5_pr_mul_snd
import Theorems.hex_fd.hex_e9.Thm_Formalism_FourierDecayAlt_P5_pr_one_fst
import Theorems.hex_d0.hex_7b.Thm_Formalism_FourierDecayAlt_P5_pr_one_snd
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_add_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_add_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_alg_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_alg_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_mul_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_mul_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_one_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_one_snd
attribute [local simp] P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
attribute [local simp] P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e


section
open Matrix
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P5
open Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T
namespace TwistedTransfer
section Frame
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
private theorem commute_io_eU (g : A) (a : S) (i j : Fin 2) : Commute (io g : SlopeTestRemainingChoices S A) (eU a i j) := by
  show (io g : SlopeTestRemainingChoices S A) * eU a i j = eU a i j * io g
  refine Matrix.ext fun x y => ?_
  simp only [io, Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, eU, Matrix.of_apply]
  split_ifs <;> simp
private theorem cj_eq_self_of_commute {f fi : A} (h2 : fi * f = 1) (x : SlopeTestRemainingChoices S A) (hx : Commute (io f : SlopeTestRemainingChoices S A) x) :
    cj f fi x = x := by
  have hfi : (io fi : SlopeTestRemainingChoices S A) * io f = 1 := by
    unfold io; rw [← map_mul (Matrix.scalar (Ix S)), h2, map_one]
  unfold cj
  rw [mul_assoc, ← hx.eq, ← mul_assoc, hfi, one_mul]
private theorem cj_sub' (f fi : A) (x y : SlopeTestRemainingChoices S A) : cj f fi (x - y) = cj f fi x - cj f fi y := by
  unfold cj; rw [mul_sub, sub_mul]
private theorem cj_add' (f fi : A) (x y : SlopeTestRemainingChoices S A) : cj f fi (x + y) = cj f fi x + cj f fi y := by
  unfold cj; rw [mul_add, add_mul]
variable {L : R.LevelData A r} {st : Fr.Start A} {f fi : A} {s : ℂ}
section Older
variable (hW : WaveHyp L st f fi s) (fw : Fr.FrameData S A) (hF : Fr.IsFrame L fw)
  (ihx : ∀ Y, Commute (io f : SlopeTestRemainingChoices S A) (fw.x Y)) (ihl : ∀ Y ∈ fw.inv, Tw f fi s (fw.l L Y))
include hW hF ihx ihl
end Older
section Letters
variable (hW : WaveHyp L st f fi s) (fw : Fr.FrameData S A) (hF : Fr.IsFrame L fw) (a : S)
  (Ya : ℂ) (m0 : Ya ∈ fw.inv)
  (ihx : ∀ Y, Commute (io f : SlopeTestRemainingChoices S A) (fw.x Y))
  (ihl : ∀ Y ∈ fw.inv, Tw f fi s (fw.l L Y))
include hW hF m0 ihx ihl
end Letters
end Frame
end TwistedTransfer
end Formalism.FourierDecayAlt.P5
end
end

set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T
open Formalism.FourierDecayAlt.P5.TwistedTransfer
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
variable {L : R.LevelData A r} {st : Fr.Start A} {f fi : A} {s : ℂ}
variable (hW : WaveHyp L st f fi s) (fw : Fr.FrameData S A) (hF : Fr.IsFrame L fw) (a : S)
  (Ya : ℂ) (m0 : Ya ∈ fw.inv)
  (ihx : ∀ Y, Commute (io f : SlopeTestRemainingChoices S A) (fw.x Y))
  (ihl : ∀ Y ∈ fw.inv, Tw f fi s (fw.l L Y))
include hW hF m0 ihx ihl
namespace Formalism.FourierDecayAlt.P5.TwistedTransfer
theorem _root_.solution (mm1 : Ya - 1 ∈ fw.inv) : ∀ Y ∈ (fw.minus L a Ya).inv, Tw f fi s ((fw.minus L a Ya).l L Y) := by
  intro Y hY
  have hY0 : Y ∈ fw.inv := hY.1
  have hkap : FreeOf a (Fr.kapL L : SlopeTestRemainingChoices S A) := fun i j => by unfold Fr.kapL; exact (commute_io_eU _ a i j).symm
  show cj f fi (io (L.l0 Y) + Fr.kapL L * ins a !![fw.ee Y, 0;
      -((fw.q (Ya - 1) / (Ya - Y - 1)) • (fw.xi Ya * fw.xi (Ya - 1))), fw.xi Ya * fw.ee Y * fw.x Ya - fw.DD Y Ya + Fr.tz L]) =
    io (L.l0 Y) + Fr.kapL L * ins a !![fw.ee Y, 0;
      -((fw.q (Ya - 1) / (Ya - Y - 1)) • (fw.xi Ya * fw.xi (Ya - 1))), fw.xi Ya * fw.ee Y * fw.x Ya - fw.DD Y Ya + Fr.tz L] -
      s • (1 : SlopeTestRemainingChoices S A)
  rw [ins_combine_mk a _ _ hkap]
  refine tw_ins_mk a s _ _ _ _ ?_ ?_ ?_ ?_
  · exact ihl Y hY0
  · have e : io (L.l0 Y) + Fr.kapL L * (fw.xi Ya * fw.ee Y * fw.x Ya - fw.DD Y Ya + Fr.tz L) =
        (io (L.l0 Y) + Fr.kapL L * (fw.xi Ya * fw.ee Y * fw.x Ya)) - Fr.kapL L * fw.DD Y Ya + Fr.kapL L * Fr.tz L := by
      rw [mul_add, mul_sub]
      abel
    have hl' : cj f fi (fw.xi Ya * fw.l L Y * fw.x Ya) = fw.xi Ya * fw.l L Y * fw.x Ya - s • (1 : SlopeTestRemainingChoices S A) :=
      tw_xi_l_x hW fw hF ihx ihl Y hY0 Ya m0
    show cj f fi _ = _ - s • (1 : SlopeTestRemainingChoices S A)
    rw [e, io_l0_add_kapL_eq hW fw hF Y Ya m0, cj_add', cj_sub', hl', cj_kapL_DD hW fw hF ihx ihl Y hY0 Ya m0,
      cj_eq_self_of_commute hW.fi_f _ (hW.kap.mul_right hW.tz)]
    abel
  · exact cj_eq_self_of_commute hW.fi_f _ (hW.kap.mul_right (Commute.zero_right _))
  · have h1 := io_commute_xi hW fw hF ihx ihl Ya m0
    have h2 := io_commute_xi hW fw hF ihx ihl (Ya - 1) mm1
    exact cj_eq_self_of_commute hW.fi_f _ (hW.kap.mul_right ((h1.mul_right h2).smul_right _).neg_right)
end Formalism.FourierDecayAlt.P5.TwistedTransfer
