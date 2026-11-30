-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.sum_compA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:30:06.763128+00:00
-- url     : https://prove2.me/submissions/acedb19e-adff-4da4-9928-2ece1c1cddd1

import Definitions.hex_f3.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumPosOfPer
import Definitions.hex_49.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrameZeroStrictMono
import Theorems.hex_c7.hex_a8.Thm_Formalism_MainNotions_SelectionLemmas_Pf_thirty_two_Y_le_a
import Theorems.hex_31.hex_08.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sumBin_eq
import Theorems.hex_d1.hex_07.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_M_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_80.hex_15.Thm_Formalism_MainNotions_SelectionLemmas_Pf_Et_le
import Theorems.hex_9f.hex_92.Thm_Formalism_MainNotions_SelectionLemmas_Pf_Tj_ge
import Theorems.hex_e9.hex_06.Thm_Formalism_MainNotions_SelectionLemmas_Pf_basics
import Theorems.hex_65.hex_39.Thm_Formalism_MainNotions_SelectionLemmas_Pf_choose_add_mul_one_sub_le_pow_mul_choose_add
import Theorems.hex_e0.hex_1c.Thm_Formalism_MainNotions_SelectionLemmas_Pf_den_pos
import Theorems.hex_98.hex_30.Thm_Formalism_MainNotions_SelectionLemmas_Pf_top_occurs_in_at_most_two_segments


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Finset Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (hX : X.Hyp p K) (hLa : (1088 : ℝ) ≤ X.CLa) (hk : (1088 : ℝ) ≤ X.Ck) (t : Fin n')
    (ht : t ∈ X.F.TT) : sumBin r K (X.deg t) * (1 - 5 / X.Y) ≤ sumBin r K (X.a' p K t) := by
  have B := basics hX
  have hk0 : (0 : ℝ) < Dat.k (r := r) K := by linarith [B.k5]
  have hY0 : (0 : ℝ) < X.Y := by linarith [B.Y1]
  have hu : 0 < Dat.k (r := r) K * X.Y := by positivity
  have ha0 : 0 ≤ X.a := by have := thirty_two_Y_le_a hX; linarith

  have hE0 : (X.E₀ : ℝ) * (Dat.k (r := r) K * X.Y) ≤ X.a := by
    have h1 := Tj_ge hX 0
    have d1 := den_pos hX 0
    unfold Tj at h1
    rw [le_div_iff₀ d1] at h1
    have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ X.F.dist 0 (X.F.fr (0 - 1) 0) := one_le_pow₀ B.p1.le
    have w1 : Dat.k (r := r) K * X.Y ≤
        8 * X.Y * Dat.k (r := r) K ^ 2 * (X.Ns : ℝ) * (p : ℝ) ^ X.F.dist 0 (X.F.fr (0 - 1) 0) := by
      have a1 : Dat.k (r := r) K * X.Y ≤ 8 * X.Y * Dat.k (r := r) K ^ 2 := by nlinarith [B.k5]
      have a2 : 8 * X.Y * Dat.k (r := r) K ^ 2 ≤ 8 * X.Y * Dat.k (r := r) K ^ 2 * (X.Ns : ℝ) :=
        le_mul_of_one_le_right (by positivity) B.Ns1
      have a3 : 8 * X.Y * Dat.k (r := r) K ^ 2 * (X.Ns : ℝ) ≤
          8 * X.Y * Dat.k (r := r) K ^ 2 * (X.Ns : ℝ) * (p : ℝ) ^ X.F.dist 0 (X.F.fr (0 - 1) 0) :=
        le_mul_of_one_le_right (by have := B.Ns1; positivity) hp1
      linarith
    have hE : (X.E₀ : ℝ) ≤ 4 * (p : ℝ) * ((X.E₀ : ℝ) + X.mStar + 1) := by
      have e0 : (0 : ℝ) ≤ X.E₀ := Nat.cast_nonneg _
      have m0 : (0 : ℝ) ≤ X.mStar := Nat.cast_nonneg _
      nlinarith [B.p1]
    calc (X.E₀ : ℝ) * (Dat.k (r := r) K * X.Y)
        ≤ (4 * (p : ℝ) * ((X.E₀ : ℝ) + X.mStar + 1)) *
          (8 * X.Y * Dat.k (r := r) K ^ 2 * (X.Ns : ℝ) * (p : ℝ) ^ X.F.dist 0 (X.F.fr (0 - 1) 0)) :=
          mul_le_mul hE w1 hu.le (le_trans (Nat.cast_nonneg _) hE)
      _ ≤ X.a := h1

  have hEt : (X.Et p K t : ℝ) * (Dat.k (r := r) K * X.Y) ≤ 4 * X.a := by
    have h1 := Et_le top_occurs_in_at_most_two_segments hX t
    rw [le_div_iff₀ (by positivity)] at h1
    have hNk : (X.Ns : ℝ) ≤ Dat.k (r := r) K := by
      unfold Dat.k
      have := hX.NsK
      exact_mod_cast (by omega : X.Ns ≤ r + K)
    have h2 : 4 * (X.Ns : ℝ) * X.a ≤ 4 * Dat.k (r := r) K * X.a := by nlinarith
    have h3 : Dat.k (r := r) K * ((X.Et p K t : ℝ) * (Dat.k (r := r) K * X.Y)) ≤ Dat.k (r := r) K * (4 * X.a) := by
      nlinarith
    exact le_of_mul_le_mul_left h3 hk0
  have hdeg := (hX.degs t ht).1
  have hnat : X.deg t ≤ X.a' p K t + X.E' t + X.Et p K t := by
    unfold Dat.a' Dat.d
    rw [if_pos ht]
    omega
  have hnat' : (X.deg t : ℝ) ≤ (X.a' p K t : ℝ) + X.E' t + X.Et p K t := by exact_mod_cast hnat
  have hE' : (X.E' t : ℝ) ≤ X.E₀ := by exact_mod_cast hX.E'le t ht
  set θ : ℝ := 5 / (Dat.k (r := r) K * X.Y) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one hu]
    nlinarith [B.k5, B.Y1]
  have key : (X.E₀ : ℝ) + X.Et p K t ≤ θ * X.deg t := by
    rw [hθ, div_mul_eq_mul_div, le_div_iff₀ hu]
    nlinarith
  have hcmp := choose_add_mul_one_sub_le_pow_mul_choose_add (X.a' p K t) (X.deg t) (r + K - 1) 1 θ hθ1 (fun l _ => by
    have hl : (0 : ℝ) ≤ θ * (1 + l) := by positivity
    calc ((X.deg t : ℝ) + 1 + l) * (1 - θ) = (X.deg t : ℝ) + 1 + l - θ * X.deg t - θ * (1 + l) := by ring
      _ ≤ 1 * ((X.a' p K t : ℝ) + 1 + l) := by linarith)
  rw [one_pow, one_mul] at hcmp
  rw [sumBin_eq, sumBin_eq]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hcmp
  have hM := sum_M_le (r := r) (K := K)
  have : ((r + K - 1 : ℕ) : ℝ) * θ ≤ 5 / X.Y := by
    calc ((r + K - 1 : ℕ) : ℝ) * θ ≤ Dat.k (r := r) K * θ := mul_le_mul_of_nonneg_right hM hθ0
      _ = 5 / X.Y := by rw [hθ]; field_simp
  linarith
end Formalism.MainNotions.SelectionLemmas.Pf
