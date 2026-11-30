-- Prove2me | solution 1 for PositivityTheory.KB.AffineStabilizerVanishing.dC_prismH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:51:34.245682+00:00
-- url     : https://prove2.me/submissions/67b8ede2-daaf-4655-905f-06a497fd5241

import Definitions.hex_09.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_EvFinsetSum
import Definitions.hex_bc.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_TkFcPzTop
import Theorems.hex_e3.hex_fd.Thm_PositivityTheory_KB_AffineStabilizerVanishing_dC_tk
import Theorems.hex_ae.hex_77.Thm_PositivityTheory_KB_AffineStabilizerVanishing_fc_pz_lt
import Theorems.hex_3c.hex_95.Thm_PositivityTheory_KB_AffineStabilizerVanishing_fc_pz_gt
import Theorems.hex_af.hex_0b.Thm_PositivityTheory_KB_AffineStabilizerVanishing_fc_pz_diag
import Theorems.hex_09.hex_90.Thm_PositivityTheory_KB_AffineStabilizerVanishing_fc_pz_zero
import Theorems.hex_fd.hex_e1.Thm_PositivityTheory_KB_AffineStabilizerVanishing_tk_fc_pz_top
import Theorems.hex_db.hex_e2.Thm_PositivityTheory_KB_AffineStabilizerVanishing_tk_pz_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open UpperTheory.V.KT UpperTheory.V.KL
namespace PositivityTheory.KB.AffineStabilizerVanishing
open PositivityTheory.KB
section Seq
variable {Y : Type}
variable (v : Y → Y) (f : ℕ → Y)
end Seq
private theorem signed_double_sum_prism_identity (A T : ℕ → ℕ → ℝ) (D : ℕ → ℝ)
    (h1 : ∀ i l, l < i → T i l = A (i - 1) l) (h2 : ∀ i, T i i = D i)
    (h3 : ∀ i, T i (i + 1) = D (i + 1)) (h4 : ∀ i l, i + 1 < l → T i l = A i (l - 1)) (M : ℕ) :
    ∑ i ∈ Finset.range (M + 1), (-1 : ℝ) ^ i * ∑ l ∈ Finset.range (M + 2), (-1 : ℝ) ^ l * T i l
      = D 0 - D (M + 1) - ∑ l ∈ Finset.range (M + 1), (-1 : ℝ) ^ l * ∑ i ∈ Finset.range M, (-1 : ℝ) ^ i * A i l := by
  induction M with
  | zero =>
    have e := h3 0
    simp only [zero_add] at e
    simp [Finset.sum_range_succ, h2, e]
    ring
  | succ M ih =>
    have hs : ((-1 : ℝ) ^ M) * (-1) ^ M = 1 := by rw [← mul_pow]; norm_num
    have hA : ∑ i ∈ Finset.range (M + 1), (-1 : ℝ) ^ i * ∑ l ∈ Finset.range (M + 1 + 2), (-1 : ℝ) ^ l * T i l
        = ∑ i ∈ Finset.range (M + 1), (-1 : ℝ) ^ i * ∑ l ∈ Finset.range (M + 2), (-1 : ℝ) ^ l * T i l
          + (-1 : ℝ) ^ M * ∑ i ∈ Finset.range (M + 1), (-1 : ℝ) ^ i * A i (M + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [show M + 1 + 2 = M + 2 + 1 by omega, Finset.sum_range_succ, h4 i (M + 2) (by omega),
        show M + 2 - 1 = M + 1 by omega]
      ring
    have hB : ∑ l ∈ Finset.range (M + 1 + 2), (-1 : ℝ) ^ l * T (M + 1) l
        = ∑ l ∈ Finset.range (M + 1), (-1 : ℝ) ^ l * A M l - (-1 : ℝ) ^ M * D (M + 1)
          + (-1 : ℝ) ^ M * D (M + 1 + 1) := by
      rw [show M + 1 + 2 = M + 1 + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        h2 (M + 1), h3 (M + 1)]
      have e : ∑ l ∈ Finset.range (M + 1), (-1 : ℝ) ^ l * T (M + 1) l
          = ∑ l ∈ Finset.range (M + 1), (-1 : ℝ) ^ l * A M l :=
        Finset.sum_congr rfl fun l hl => by
          rw [Finset.mem_range] at hl
          rw [h1 (M + 1) l (by omega), Nat.add_sub_cancel]
      rw [e]
      ring
    have hC : ∑ l ∈ Finset.range (M + 1 + 1), (-1 : ℝ) ^ l * ∑ i ∈ Finset.range (M + 1), (-1 : ℝ) ^ i * A i l
        = ∑ l ∈ Finset.range (M + 1), (-1 : ℝ) ^ l * ∑ i ∈ Finset.range M, (-1 : ℝ) ^ i * A i l
          - (-1 : ℝ) ^ M * ∑ i ∈ Finset.range M, (-1 : ℝ) ^ i * A i (M + 1)
          + (-1 : ℝ) ^ M * ∑ l ∈ Finset.range (M + 1), (-1 : ℝ) ^ l * A M l - A M (M + 1) := by
      have inner : ∀ l, ∑ i ∈ Finset.range (M + 1), (-1 : ℝ) ^ i * A i l
          = ∑ i ∈ Finset.range M, (-1 : ℝ) ^ i * A i l + (-1 : ℝ) ^ M * A M l :=
        fun l => Finset.sum_range_succ _ _
      simp only [inner, mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_range_succ _ (M + 1), Finset.sum_range_succ _ (M + 1)]
      have e : ∑ l ∈ Finset.range (M + 1), (-1 : ℝ) ^ l * ((-1 : ℝ) ^ M * A M l)
          = (-1 : ℝ) ^ M * ∑ l ∈ Finset.range (M + 1), (-1 : ℝ) ^ l * A M l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [e]
      linear_combination (-(A M (M + 1))) * hs
    have hD : ∑ i ∈ Finset.range (M + 1), (-1 : ℝ) ^ i * A i (M + 1)
        = ∑ i ∈ Finset.range M, (-1 : ℝ) ^ i * A i (M + 1) + (-1 : ℝ) ^ M * A M (M + 1) :=
      Finset.sum_range_succ _ _
    rw [Finset.sum_range_succ _ (M + 1), hA, hB, ih, hC, hD]
    linear_combination (A M (M + 1) + D (M + 1) - D (M + 1 + 1)) * hs
end PositivityTheory.KB.AffineStabilizerVanishing
end
end

set_option autoImplicit false
noncomputable section
open UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.AffineStabilizerVanishing
open PositivityTheory.KB
namespace PositivityTheory.KB.AffineStabilizerVanishing
theorem _root_.solution {Y : Type} (v : Y → Y) (m : ℕ) (F : (Fin (m + 2) → Y) → ℝ) (hF : dC F = 0)
    (f : ℕ → Y) : dC (prismH v m F) (tk (m + 2) f) = F (tk (m + 2) fun j => v (f j)) - F (tk (m + 2) f) := by
  have hz : ∀ i, ∑ l ∈ Finset.range (m + 1 + 2), (-1 : ℝ) ^ l * F (tk (m + 2) (fc l (pz v i f))) = 0 := by
    intro i
    have e := dC_tk (n := m + 1) F (pz v i f)
    rw [hF] at e
    exact e.symm.trans rfl
  have key := signed_double_sum_prism_identity (fun i l => F (tk (m + 2) (pz v i (fc l f))))
    (fun i l => F (tk (m + 2) (fc l (pz v i f)))) (fun i => F (tk (m + 2) (fc i (pz v i f))))
    (fun i l h => by simp only [fc_pz_lt v f h]) (fun i => rfl)
    (fun i => by simp only [fc_pz_diag v f i]) (fun i l h => by simp only [fc_pz_gt v f h]) (m + 1)
  beta_reduce at key
  simp only [hz, mul_zero, Finset.sum_const_zero] at key
  rw [fc_pz_zero v f] at key
  have e7 : F (tk (m + 2) (fc (m + 1 + 1) (pz v (m + 1 + 1) f))) = F (tk (m + 2) f) :=
    congrArg F (tk_fc_pz_top v f m)
  rw [e7] at key
  have hP : ∀ l, prismH v m F (tk (m + 1) (fc l f))
      = ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * F (tk (m + 2) (pz v i (fc l f))) := by
    intro l
    unfold prismH
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [tk_pz_ext v m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  rw [dC_tk]
  simp only [hP]
  linarith
end PositivityTheory.KB.AffineStabilizerVanishing
