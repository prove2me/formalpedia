-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.Hens.stage_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T16:02:25.259772+00:00
-- url     : https://prove2.me/submissions/a2086b31-801d-4744-8e5a-9093f32fdedf

import Mathlib
import Definitions.hex_0e.hex_71.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHensA
import Definitions.hex_aa.hex_61.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHens
import Theorems.hex_0d.hex_c7.Thm_PositivityTheory_HtPt_Htat_Hens_stage_inj
import Theorems.hex_44.hex_94.Thm_PositivityTheory_HtPt_Htat_Hens_stage_int
import Theorems.hex_67.hex_76.Thm_PositivityTheory_HtPt_Htat_Hens_stage_den
import Theorems.hex_70.hex_f2.Thm_PositivityTheory_HtPt_Htat_Hens_stage_reg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.Hens
open CategoryTheory Polynomial IsLocalRing TensorProduct
variable {R : Type} [CommRing R] [IsDomain R] {S : Type} [CommRing S] [Algebra R S] [Algebra.Etale R S]
namespace PositivityTheory.HtPt.Htat.Hens
theorem _root_.solution [IsIntegrallyClosed R] (x : S) :
    ∃ (e y : S) (r : R), e * e = e ∧ e * x = x ∧ r ≠ 0 ∧ x * y = algebraMap R S r * e := by
  obtain ⟨z, hz⟩ := stage_reg (R := R) (algebraMap S (S ⊗[R] FractionRing R) x)
  have hi : IsIntegral S (algebraMap S (S ⊗[R] FractionRing R) x * z) :=
    ⟨X ^ 2 - X, monic_X_pow_sub (degree_X_le.trans_lt (by norm_num)), by
      simp only [eval₂_sub, eval₂_X_pow, eval₂_X]
      linear_combination z * hz⟩
  obtain ⟨e, he⟩ := stage_int hi
  obtain ⟨r, y, hr, hy⟩ := stage_den z
  refine ⟨e, y, r, stage_inj (R := R) ?_, stage_inj (R := R) ?_, hr, stage_inj (R := R) ?_⟩
  · rw [map_mul, he]; linear_combination z * hz
  · rw [map_mul, he]; linear_combination hz
  · rw [map_mul, map_mul, he, hy]; ring
end PositivityTheory.HtPt.Htat.Hens
