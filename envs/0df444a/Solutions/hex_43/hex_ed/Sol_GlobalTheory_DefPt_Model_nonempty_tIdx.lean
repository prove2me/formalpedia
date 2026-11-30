-- Prove2me | solution 1 for GlobalTheory.DefPt.Model.nonempty_tIdx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:03:38.632168+00:00
-- url     : https://prove2.me/submissions/0b243ad6-7738-4f8b-9068-b85bc836fc1c

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTvalNeZero
import Theorems.hex_f4.hex_10.Thm_GlobalTheory_DualWeyl_dim_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefPt GlobalTheory.DefPt.Model
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl MvPolynomial GlobalTheory.DefPt
open scoped Matrix
variable {T : Type} [Fintype T] [DecidableEq T] {N : T → ℕ} {n : ℕ}
namespace GlobalTheory.DefPt.Model
theorem _root_.solution (la : ∀ t, Fin (N t) → ℕ) (h : ∀ t, Antitone (la t)) : Nonempty (TIdx la) :=
  ⟨fun t => (Fintype.card_pos_iff.1 (dim_eq_card (la t) ▸ dim_pos (h t))).some⟩
end GlobalTheory.DefPt.Model
