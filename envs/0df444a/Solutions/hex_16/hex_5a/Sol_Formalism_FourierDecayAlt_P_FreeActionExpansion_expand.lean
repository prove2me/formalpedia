-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.FreeActionExpansion.expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:42:21.388522+00:00
-- url     : https://prove2.me/submissions/6b0a71c6-9a7c-4515-afea-c9028a767654

import Definitions.hex_c5.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionUpdateSums
import Definitions.hex_86.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeActionExpansion
import Theorems.hex_ff.hex_ea.Thm_Formalism_FourierDecayAlt_P_FreeActionExpansion_J_lift
import Theorems.hex_ed.hex_0e.Thm_Formalism_FourierDecayAlt_P_FreeActionExpansion_comm_ins_uinv
import Theorems.hex_df.hex_c7.Thm_Formalism_FourierDecayAlt_P_FreeActionExpansion_freeOf_JL
import Theorems.hex_a0.hex_74.Thm_Formalism_FourierDecayAlt_P_FreeActionExpansion_freeOf_UUiw
import Theorems.hex_10.hex_e7.Thm_Formalism_FourierDecayAlt_P_FreeActionExpansion_act_ins
import Theorems.hex_44.hex_0b.Thm_Formalism_FourierDecayAlt_P_FreeActionExpansion_letters_zero
import Theorems.hex_6e.hex_21.Thm_Formalism_FourierDecayAlt_P_FreeActionExpansion_pair_eq_sum_split_coord
import Theorems.hex_5e.hex_a2.Thm_Formalism_FourierDecayAlt_P_FreeActionExpansion_act_lin
import Theorems.hex_8a.hex_a6.Thm_Formalism_FourierDecayAlt_P_CoordinateFlipUpdateSums_act_place
import Theorems.hex_61.hex_92.Thm_Formalism_FourierDecayAlt_P_CoordinateFlipUpdateSums_freeOf_io
import Theorems.hex_0a.hex_2c.Thm_Formalism_FourierDecayAlt_P_CoordinateFlipUpdateSums_freeOf_mul
import Theorems.hex_15.hex_6e.Thm_Formalism_FourierDecayAlt_P_CoordinateFlipUpdateSums_update_zero_of
import Theorems.hex_5f.hex_af.Thm_Formalism_FourierDecayAlt_P_GramProductIdentities_act_mul
import Theorems.hex_65.hex_8e.Thm_Formalism_FourierDecayAlt_P_word_free_of_unused_positions


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FreeActionExpansion
open Finset Polynomial Formalism.FourierDecayAlt.FormPairingAction Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P.GramProductIdentities Formalism.FourierDecayAlt.P.CoordinateFlipUpdateSums
open scoped Matrix
variable {A S V : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S]
  [DecidableEq S] [AddCommGroup V] [Module ℂ V] [Module A V] [IsScalarTower ℂ A V]
namespace Formalism.FourierDecayAlt.P.FreeActionExpansion
theorem _root_.solution (ρ : Rep A V) (QQ : ℂ → M2 A) (f : A) (s : ℂ) (w : List (Letter ℂ S))
    (vA vB vAv vBv : A[X]) (x : Ix S → V) (Ξ : F7.Sesq (Ix S → V))
    (hΞ : ∀ X X', Ξ X X' = frm ρ (RRw QQ w * Vw f s w) X X') (hx : SupportedOnUsedSlots w x) :
    ∀ L : List (Letter ℂ S), (∀ l ∈ L, l.plus = true ∧ l.pt.im = 0) → (L.map Letter.intersection_update_fsHerm_neg_one).Nodup →
      (∀ l ∈ L, l.intersection_update_fsHerm_neg_one ∉ w.map Letter.intersection_update_fsHerm_neg_one) → ∀ P P' : A,
      pair ρ (act (JL L * RRw QQ w * Vw f s (L ++ w)) (P • letters vA vB L x))
          (P' • letters vAv vBv (L.map dl) x) =
        F7.Fw Ξ x x (L.map fun l => ((⟨vA, vB, vAv, vBv, s⟩ : F7.Dat A), l.pt.re)) P P' := by
  intro L
  induction L with
  | nil =>
    intro _ _ _ P P'
    simp only [JL, one_mul, List.nil_append, letters, List.map_nil, F7.Fw, hΞ, frm]
  | cons l L ih =>
    intro hL hnd hw P P'
    obtain ⟨hpl, him⟩ := hL l (by simp)
    have hL' : ∀ l' ∈ L, l'.plus = true ∧ l'.pt.im = 0 := fun l' h => hL l' (by simp [h])
    rw [List.map_cons, List.nodup_cons] at hnd
    have hw' : ∀ l' ∈ L, l'.intersection_update_fsHerm_neg_one ∉ w.map Letter.intersection_update_fsHerm_neg_one := fun l' h => hw l' (by simp [h])
    have haw : l.intersection_update_fsHerm_neg_one ∉ w.map Letter.intersection_update_fsHerm_neg_one := hw l (by simp)
    have haL : l.intersection_update_fsHerm_neg_one ∉ L.map Letter.intersection_update_fsHerm_neg_one := hnd.1
    have hpt : l.pt = (l.pt.re : ℂ) := Complex.ext (by simp) (by simp [him])

    have hJL := freeOf_JL (A := A) l.intersection_update_fsHerm_neg_one L (fun l' h => (hL' l' h).1) haL
    have hRR := (Formalism.FourierDecayAlt.P.word_free_of_unused_positions ℂ A S QQ w l.intersection_update_fsHerm_neg_one haw).1
    have hUU := freeOf_UUiw (A := A) l.intersection_update_fsHerm_neg_one s (L ++ w) (by
      rw [List.map_append, List.mem_append, not_or]; exact ⟨haL, haw⟩)
    have hC : FreeOf l.intersection_update_fsHerm_neg_one (JL L * RRw QQ w * io f : SlopeTestRemainingChoices S A) :=
      freeOf_mul (freeOf_mul hJL hRR) (freeOf_io l.intersection_update_fsHerm_neg_one f)
    have hG : FreeOf l.intersection_update_fsHerm_neg_one (JL L * RRw QQ w * Vw f s (L ++ w) : SlopeTestRemainingChoices S A) := by
      unfold Vw; exact freeOf_mul (freeOf_mul hJL hRR) (freeOf_mul (freeOf_io l.intersection_update_fsHerm_neg_one f) hUU)
    have hop : JL (l :: L) * RRw QQ w * Vw f s ((l :: L) ++ w) =
        ins l.intersection_update_fsHerm_neg_one (lift0 (Formalism.YangianSpanCharacter.T.J A)) * (ins l.intersection_update_fsHerm_neg_one (lift0 (Formalism.YangianSpanCharacter.T.Uinv (A := A) s)) *
          (JL L * RRw QQ w * Vw f s (L ++ w))) := by
      have hc := (comm_ins_uinv hC s).eq
      simp only [JL, hpl, if_true, J_lift, Vw, List.cons_append, UUiw]
      calc ins l.intersection_update_fsHerm_neg_one (lift0 (Formalism.YangianSpanCharacter.T.J A)) * JL L * RRw QQ w *
            (io f * (ins l.intersection_update_fsHerm_neg_one (lift0 (Formalism.YangianSpanCharacter.T.Uinv s)) * UUiw s (L ++ w)))
          = ins l.intersection_update_fsHerm_neg_one (lift0 (Formalism.YangianSpanCharacter.T.J A)) * ((JL L * RRw QQ w * io f) *
              ins l.intersection_update_fsHerm_neg_one (lift0 (Formalism.YangianSpanCharacter.T.Uinv s)) * UUiw s (L ++ w)) := by simp only [mul_assoc]
        _ = ins l.intersection_update_fsHerm_neg_one (lift0 (Formalism.YangianSpanCharacter.T.J A)) * (ins l.intersection_update_fsHerm_neg_one (lift0 (Formalism.YangianSpanCharacter.T.Uinv s)) *
              (JL L * RRw QQ w * io f) * UUiw s (L ++ w)) := by rw [hc]
        _ = _ := by simp only [mul_assoc]
    rw [hop, act_mul, act_mul]

    have hx0 : ∀ u, u l.intersection_update_fsHerm_neg_one ≠ 0 → x u = 0 := fun u hu => hx u ⟨l.intersection_update_fsHerm_neg_one, haw, hu⟩
    have hX := letters_zero vA vB l.intersection_update_fsHerm_neg_one x hx0 L haL
    have hX' := letters_zero vAv vBv l.intersection_update_fsHerm_neg_one x hx0 (L.map dl) (by
      rwa [List.map_map, show (Letter.intersection_update_fsHerm_neg_one ∘ dl : Letter ℂ S → S) = Letter.intersection_update_fsHerm_neg_one from
        funext fun l' => by by_cases h : l'.plus <;> simp [dl, h]])
    have hdl : dl l = ⟨false, l.intersection_update_fsHerm_neg_one, l.pt + 1⟩ := by simp [dl, hpl]
    have hΦ : P • letters vA vB (l :: L) x = fun u =>
        (fun i : Fin 2 => P * (if i = 0 then evC vA l.pt else evC vB l.pt)) (u l.intersection_update_fsHerm_neg_one) •
          letters vA vB L x (Function.update u l.intersection_update_fsHerm_neg_one 0) := by
      funext u
      simp only [letters, placeV, Pi.smul_apply, mul_smul]
    have hΦ' : P' • letters vAv vBv ((l :: L).map dl) x = fun u =>
        (P' * (if u l.intersection_update_fsHerm_neg_one = 0 then evC vAv (l.pt + 1) else evC vBv (l.pt + 1))) •
          letters vAv vBv (L.map dl) x (Function.update u l.intersection_update_fsHerm_neg_one 0) := by
      funext u
      simp only [List.map_cons, letters, hdl, placeV, Pi.smul_apply, mul_smul]
    rw [hΦ, hΦ']
    set X := letters vA vB L x with hXdef
    set X' := letters vAv vBv (L.map dl) x with hX'def
    set G := JL L * RRw QQ w * Vw f s (L ++ w) with hGdef
    set C : Fin 2 → A := fun i => P * (if i = 0 then evC vA l.pt else evC vB l.pt) with hCdef
    have h1 : act G (fun u => C (u l.intersection_update_fsHerm_neg_one) • X (Function.update u l.intersection_update_fsHerm_neg_one 0)) =
        fun z => act G (C (z l.intersection_update_fsHerm_neg_one) • X) (Function.update z l.intersection_update_fsHerm_neg_one 0) := funext (act_place hG X hX C)
    rw [h1]
    have hv0 : ∀ u, u l.intersection_update_fsHerm_neg_one = 0 →
        act (ins l.intersection_update_fsHerm_neg_one (lift0 (Formalism.YangianSpanCharacter.T.J A))) (act (ins l.intersection_update_fsHerm_neg_one (lift0 (Formalism.YangianSpanCharacter.T.Uinv (A := A) s)))
          (fun z => act G (C (z l.intersection_update_fsHerm_neg_one) • X) (Function.update z l.intersection_update_fsHerm_neg_one 0))) u =
        s • act G (C 0 • X) u + act G (C 1 • X) u := by
      intro u hu
      rw [act_ins, Fin.sum_univ_two, act_ins, act_ins]
      simp [hu, Formalism.YangianSpanCharacter.T.J, Formalism.YangianSpanCharacter.T.Uinv, Fin.sum_univ_two, update_zero_of _ u hu, algebraMap_smul]
    have hv1 : ∀ u, u l.intersection_update_fsHerm_neg_one = 0 →
        act (ins l.intersection_update_fsHerm_neg_one (lift0 (Formalism.YangianSpanCharacter.T.J A))) (act (ins l.intersection_update_fsHerm_neg_one (lift0 (Formalism.YangianSpanCharacter.T.Uinv (A := A) s)))
          (fun z => act G (C (z l.intersection_update_fsHerm_neg_one) • X) (Function.update z l.intersection_update_fsHerm_neg_one 0))) (Function.update u l.intersection_update_fsHerm_neg_one 1) =
        -act G (C 0 • X) u := by
      intro u hu
      rw [act_ins, Fin.sum_univ_two, act_ins, act_ins]
      simp [hu, Formalism.YangianSpanCharacter.T.J, Formalism.YangianSpanCharacter.T.Uinv, Fin.sum_univ_two, update_zero_of _ u hu]
    have eA : F7.evR vA l.pt.re = evC vA l.pt := by unfold F7.evR evC; rw [← hpt]
    have eB : F7.evR vB l.pt.re = evC vB l.pt := by unfold F7.evR evC; rw [← hpt]
    have eAv : F7.evR vAv (l.pt.re + 1) = evC vAv (l.pt + 1) := by
      unfold F7.evR evC; rw [Complex.ofReal_add, Complex.ofReal_one, ← hpt]
    have eBv : F7.evR vBv (l.pt.re + 1) = evC vBv (l.pt + 1) := by
      unfold F7.evR evC; rw [Complex.ofReal_add, Complex.ofReal_one, ← hpt]
    simp only [List.map_cons, F7.Fw]
    rw [← ih hL' hnd.2 hw', ← ih hL' hnd.2 hw', eA, eB, eAv, eBv, act_lin]
    rw [pair_eq_sum_split_coord l.intersection_update_fsHerm_neg_one, pair_eq_sum_split_coord l.intersection_update_fsHerm_neg_one, pair_eq_sum_split_coord l.intersection_update_fsHerm_neg_one, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u l.intersection_update_fsHerm_neg_one = 0
    · rw [if_pos hu, if_pos hu, if_pos hu, hv0 u hu, hv1 u hu]
      have hX'1 : X' (Function.update u l.intersection_update_fsHerm_neg_one 1) = 0 := hX' _ (by simp)
      simp only [Pi.smul_apply, hX'1, smul_zero, map_zero, add_zero, Function.update_self,
        Function.update_idem, update_zero_of _ u hu, hu, if_true, hCdef]
      simp only [show ((1 : Fin 2) = 0) = False from by decide, if_false, Pi.add_apply, Pi.smul_apply, map_add, map_neg,
        map_smul, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    · rw [if_neg hu, if_neg hu, if_neg hu, sub_zero]
end Formalism.FourierDecayAlt.P.FreeActionExpansion
