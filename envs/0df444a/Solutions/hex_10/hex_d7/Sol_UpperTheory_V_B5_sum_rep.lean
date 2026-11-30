-- Prove2me | solution 1 for UpperTheory.V.B5.sum_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:55:25.017737+00:00
-- url     : https://prove2.me/submissions/1cfceb7c-3fc4-4039-aae2-2b3e221bda67

import Definitions.hex_73.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_CoefMapSingle
import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
import Theorems.hex_b3.hex_8c.Thm_UpperTheory_V_B5_mk_rep
import Theorems.hex_ad.hex_d4.Thm_UpperTheory_V_B5_mk_eq_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.B5
open UpperTheory.V.Bern UpperTheory.V.B4
variable (A : Type) [CommRing A] {Γ : Type} [CommGroup Γ]
variable {A}
namespace UpperTheory.V.B5
theorem _root_.solution [Fintype Γ] {M : Type} [AddCommMonoid M] {c : Γ} (h2 : c * c = 1) (h1 : c ≠ 1) (f : Γ → M) :
    ∑ g, f g = ∑ i : Qc c, (f (rep i) + f (c * rep i)) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (Qc.mk c) f]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : Finset.univ.filter (fun g => Qc.mk c g = i) = {rep i, c * rep i} := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    rw [← mk_eq_mk h2, mk_rep, eq_comm]
  rw [this, Finset.sum_pair]
  intro h
  exact h1 (by simpa using h)
end UpperTheory.V.B5
