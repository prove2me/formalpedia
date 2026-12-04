-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.minus_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:06:06.44735+00:00
-- url     : https://prove2.me/submissions/8d002035-2434-4fa0-8fad-8bdabc7b5bdb

import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Theorems.hex_16.hex_a6.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_SRel_m2
import Theorems.hex_b9.hex_7f.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_SRel_ins
import Theorems.hex_b2.hex_71.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_SRel_Rht0
import Theorems.hex_9f.hex_d5.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_l_rel
import Theorems.hex_00.hex_7c.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_d_rel
import Theorems.hex_24.hex_5a.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_di_rel
import Theorems.hex_a3.hex_c9.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_star_sub_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
variable {A A' : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Ring A'] [StarRing A'] [Algebra ℂ A']
  [StarModule ℂ A'] {S : Type} [Fintype S] [DecidableEq S] {r : ℕ}
omit [StarModule ℂ A] [StarModule ℂ A']
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution {R : SRel A A'} {I : Set ℂ} {L : LevelData A r} {L' : LevelData A' r} (hL : FnRel R L L')
    {f : FrameData S A} {f' : FrameData S A'} (h : FrRel R I f f') (hf : IsFrame L f) (hf' : IsFrame L' f')
    (a : S) {Y : ℂ} (hr : star Y = Y) (hY : Y ∈ f.inv) (hY1 : Y - 1 ∈ f.inv) :
    FrRel R I (f.minus L a Y) (f'.minus L' a Y) := by
  have hl := l_rel hL h hf hf' (star_sub_one hr) hY1 (by rwa [sub_add_cancel])
  have hm : (R.mat (Ix S)).r (f.m L Y) (f'.m L' Y) :=
    SRel.mul _ (SRel.mul _ (di_rel hL h) (SRel.star _ hl)) (d_rel hL h)
  have z := (R.mat (Ix S)).zero
  have o := (R.mat (Ix S)).one
  refine ⟨?_, fun _ hy => h.sub hy.1, ?_, ?_, fun y hy => ?_, ?_, ?_, fun y hy => ?_, fun y hy hI => ?_, ?_, ?_⟩
  · simp only [FrameData.minus, h.inv]
  · simp only [FrameData.minus, h.q]
  · simp only [FrameData.minus, h.N]
  · exact SRel.mul _ (SRel.Rht0 a _) (h.TT y hy)
  · exact SRel.mul _ (SRel.ins a (SRel.mul _ (SRel.m2 (SRel.io hL.ζbi) z z (SRel.io hL.ζi))
      (SRel.m2 o z (SRel.mul _ (SRel.io hL.GG) hm) (SRel.io hL.GG)))) h.F
  · exact SRel.mul _ h.Fi (SRel.ins a (SRel.mul _ (SRel.m2 o z (SRel.neg hm) (SRel.io hL.GGi))
      (SRel.m2 (SRel.io hL.ζb) z z (SRel.io hL.ζ))))
  · exact SRel.mul _ (h.x y hy) (SRel.ins a (SRel.m2 (SRel.smul _ _ o) z z o))
  · exact SRel.mul _ (h.xi y hy hI) (SRel.ins a (SRel.m2 (SRel.smul _ _ o) z z o))
  · show (R.mat (Ix S)).r (f.c * ins a !![f.q (Y - 1) • f.xi (Y - 1), 0; 0, f.x Y])
      (f'.c * ins a !![f'.q (Y - 1) • f'.xi (Y - 1), 0; 0, f'.x Y])
    rw [← h.q]
    exact SRel.mul _ h.c (SRel.ins a (SRel.m2 (SRel.smul _ _ (h.xi _ (star_sub_one hr) (h.sub hY1))) z z (h.x Y hr)))
  · show (R.mat (Ix S)).r (f.ci * ins a !![(f.q (Y - 1))⁻¹ • f.x (Y - 1), 0; 0, f.xi Y])
      (f'.ci * ins a !![(f'.q (Y - 1))⁻¹ • f'.x (Y - 1), 0; 0, f'.xi Y])
    rw [← h.q]
    exact SRel.mul _ h.ci (SRel.ins a (SRel.m2 (SRel.smul _ _ (h.x _ (star_sub_one hr))) z z (h.xi Y hr (h.sub hY))))
end Formalism.FourierDecayAlt.P.NormalFormRelations
