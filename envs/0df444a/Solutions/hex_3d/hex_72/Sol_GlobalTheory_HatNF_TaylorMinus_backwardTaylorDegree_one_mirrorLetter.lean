-- Prove2me | solution 1 for GlobalTheory.HatNF.TaylorMinus.backwardTaylorDegree_one_mirrorLetter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:46:14.55171+00:00
-- url     : https://prove2.me/submissions/a4fd2966-f2a0-4af0-a34d-e48be1aa5c00

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_bd.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MinusHatsTaylorCoeffLeibnizRule
import Theorems.hex_c5.hex_27.Thm_GlobalTheory_HatNF_TaylorMinus_dg_lin
import Theorems.hex_73.hex_e1.Thm_GlobalTheory_HatNF_TaylorMinus_comm_zG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.TaylorMinus
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ}
variable {L : LevelData A r} {Y : ℂ}
namespace GlobalTheory.HatNF.TaylorMinus
theorem _root_.solution : Dg L Y 1 L.m0 := by
  show Dg L Y 1 (fun y => -L.nabs - algebraMap ℂ A (y - 1 / 2) * (L.ζ * L.GGi))
  refine dg_lin _ (L.ζ * L.GGi) (fun s => ?_) (fun m hm q => ?_)
  · rw [show Y - s - 1 / 2 = (Y - 1 / 2) - s by ring, map_sub, sub_mul, Algebra.smul_def]
    abel
  · have e1 := (hm q).2.2.2.2
    have c1 := (comm_zG hm q).eq
    have c2 := (comm_zG hm (q + 1)).eq
    have c3 := Algebra.commutes (R := ℂ) (Y - 1 / 2) (m q)
    have e0 : (-L.nabs - algebraMap ℂ A (Y - 1 / 2) * (L.ζ * L.GGi)) * m q =
        -(L.nabs * m q) - algebraMap ℂ A (Y - 1 / 2) * (L.ζ * L.GGi * m q) := by noncomm_ring
    rw [e0, e1, c1, ← mul_assoc (algebraMap ℂ A (Y - 1 / 2)) (m q) (L.ζ * L.GGi), c3, c2]
    noncomm_ring
end GlobalTheory.HatNF.TaylorMinus
