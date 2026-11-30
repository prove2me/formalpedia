-- Prove2me | solution 1 for GlobalTheory.FixedByDense.chiQ_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:57:22.243182+00:00
-- url     : https://prove2.me/submissions/921c832e-83fb-4cc0-9703-e26843e58d5d

import Mathlib
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_af.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsIsoOfGenerators
import Definitions.hex_c5.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_ZlWCbInjective
import Definitions.hex_4a.hex_3f.Def_Formalism_SharpRestriction_LevelLetterCocycles_NormLtOneIffToZMod
import Definitions.hex_5d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantsStatementHolds
import Theorems.hex_a7.hex_62.Thm_GlobalTheory_FixedByDense_zetaQ_order
import Theorems.hex_e9.hex_9d.Thm_GlobalTheory_FixedByDense_zetaQ_root

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FixedByDense
open Formalism.MainNotions Formalism.MainNotions.InvariantsGenerators Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.tableLineDegreeTwo Formalism.MainNotions.LocalSituation Topology Filter
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.FixedByDense
theorem _root_.solution (P : LocPrime l) (h : GQ l) (m : ℕ) (hm : 1 ≤ m) (hζ : h (P.ζQ m) = P.ζQ m) :
    ‖(P.χQ h : ℚ_[l]) - 1‖ ≤ (l : ℝ) ^ (-(m : ℤ)) := by
  obtain ⟨a, ha, hha⟩ := P.χQ_cyc h m (P.ζQ m) (zetaQ_root P m)
  have h1 : P.ζQ m ^ a = P.ζQ m := by rw [← hha, hζ]
  have hord := zetaQ_order P m hm
  have hz0 : P.ζQ m ≠ 0 := by
    intro h0
    have := zetaQ_root P m
    rw [h0, zero_pow (pow_ne_zero _ hl.out.ne_zero)] at this
    exact zero_ne_one this
  have hdvd : ((l : ℤ) ^ m) ∣ (1 - (a : ℤ)) := by
    rcases Nat.eq_zero_or_pos a with ha0 | hapos
    · exfalso
      rw [ha0, pow_zero] at h1
      have : orderOf (P.ζQ m) = 1 := by rw [← h1, orderOf_one]
      rw [hord] at this
      have := Nat.one_lt_pow (by omega : m ≠ 0) hl.out.one_lt
      omega
    · have h2 : P.ζQ m ^ (a - 1) = 1 := by
        apply mul_right_cancel₀ hz0
        rw [← pow_succ, Nat.sub_add_cancel hapos, h1, one_mul]
      have hd : l ^ m ∣ a - 1 := hord ▸ orderOf_dvd_of_pow_eq_one h2
      have h3 : ((l : ℤ) ^ m) ∣ ((a - 1 : ℕ) : ℤ) := by exact_mod_cast Int.natCast_dvd_natCast.2 hd
      rw [Nat.cast_sub hapos, Nat.cast_one] at h3
      rw [← neg_sub]
      exact (dvd_neg).2 h3
  have h2 : ‖(((1 - (a : ℤ)) : ℤ) : ℚ_[l])‖ ≤ (l : ℝ) ^ (-(m : ℤ)) :=
    (Padic.norm_int_le_pow_iff_dvd _ _).2 hdvd
  have h3 : (P.χQ h : ℚ_[l]) - 1 = ((P.χQ h : ℚ_[l]) - a) + -(((1 - (a : ℤ)) : ℤ) : ℚ_[l]) := by
    push_cast; ring
  rw [h3]
  refine (Padic.nonarchimedean _ _).trans (max_le ha ?_)
  rwa [norm_neg]
end GlobalTheory.FixedByDense
