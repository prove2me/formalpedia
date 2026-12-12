-- Prove2me | solution 1 for NonTracialAsymmetricBsm.thm26_wf4_separator_and_glauber_2d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:24:54.657758+00:00
-- url     : https://prove2.me/submissions/52138ded-0d58-4d0f-b826-c8a0825e8cbf

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ
import Theorems.hex_a2.hex_e4.Thm_NonTracialAsymmetricBsm_int_mul_nonneg
import Theorems.hex_2b.hex_e4.Thm_NonTracialAsymmetricBsm_int_mul_pos
import Theorems.hex_53.hex_e4.Thm_NonTracialAsymmetricBsm_int_sq_nonneg

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem solution (beN d tt : Int)
    (hbe : 0 ≤ beN) (hd : 0 < d) (htt : 0 ≤ tt) :
    wf4VecDetHom (2 * beN + 6 * d + tt) beN (5 * d) < 0 ∧
    0 < 4 * beN ^ 3 + 90 * beN ^ 2 * d + 384 * beN * d ^ 2 + 975 * d ^ 3 ∧
    (∀ alN D : Int, 0 < alN → 0 < D → 5 * alN ≤ 6 * D →
      0 < 52 * alN ^ 2 ∧
      0 < alN * (121 * D ^ 2 + 36 * alN * (3 * D - alN)) ∧
      0 < 63 * D ^ 3 + alN * (163 * D ^ 2 - 21 * alN * D - 48 * alN ^ 2)) := by
  have hd_nn : 0 ≤ d := by omega
  have hb2 : 0 ≤ beN * beN := int_sq_nonneg beN
  have hb3 : 0 ≤ (beN * beN) * beN := int_mul_nonneg hb2 hbe
  have hb4 : 0 ≤ (beN * beN) * (beN * beN) := int_mul_nonneg hb2 hb2
  have hb5 : 0 ≤ ((beN * beN) * (beN * beN)) * beN := int_mul_nonneg hb4 hbe
  have hd2 : 0 < d * d := int_mul_pos hd hd
  have hd3 : 0 < (d * d) * d := int_mul_pos hd2 hd
  have hd4 : 0 < (d * d) * (d * d) := int_mul_pos hd2 hd2
  have hd5 : 0 < ((d * d) * (d * d)) * d := int_mul_pos hd4 hd
  have ht2 : 0 ≤ tt * tt := int_sq_nonneg tt
  have ht3 : 0 ≤ (tt * tt) * tt := int_mul_nonneg ht2 htt
  have p41 : 0 ≤ ((beN * beN) * (beN * beN)) * d := int_mul_nonneg hb4 hd_nn
  have p32 : 0 ≤ ((beN * beN) * beN) * (d * d) := int_mul_nonneg hb3 (by omega)
  have p23 : 0 ≤ (beN * beN) * ((d * d) * d) := int_mul_nonneg hb2 (by omega)
  have p14 : 0 ≤ beN * ((d * d) * (d * d)) := int_mul_nonneg hbe (by omega)
  have p31 : 0 ≤ ((beN * beN) * beN) * d := int_mul_nonneg hb3 hd_nn
  have p22 : 0 ≤ (beN * beN) * (d * d) := int_mul_nonneg hb2 (by omega)
  have p13 : 0 ≤ beN * ((d * d) * d) := int_mul_nonneg hbe (by omega)
  have p21 : 0 ≤ (beN * beN) * d := int_mul_nonneg hb2 hd_nn
  have p12 : 0 ≤ beN * (d * d) := int_mul_nonneg hbe (by omega)
  have p11 : 0 ≤ beN * d := int_mul_nonneg hbe hd_nn
  have c0 : 0 < 80 * (((beN * beN) * (beN * beN)) * beN)
      + 1104 * (((beN * beN) * (beN * beN)) * d)
      + 6274 * (((beN * beN) * beN) * (d * d))
      + 17876 * ((beN * beN) * ((d * d) * d))
      + 19365 * (beN * ((d * d) * (d * d)))
      + 5375 * (((d * d) * (d * d)) * d) := by omega
  have c1 : 0 ≤ tt * (224 * ((beN * beN) * (beN * beN))
      + 2688 * (((beN * beN) * beN) * d)
      + 13763 * ((beN * beN) * (d * d))
      + 35845 * (beN * ((d * d) * d))
      + 55125 * ((d * d) * (d * d))) := int_mul_nonneg htt (by omega)
  have c2 : 0 ≤ (tt * tt) * (164 * ((beN * beN) * beN)
      + 1548 * ((beN * beN) * d)
      + 4845 * (beN * (d * d))
      + 6000 * ((d * d) * d)) := int_mul_nonneg ht2 (by omega)
  have c3 : 0 ≤ ((tt * tt) * tt) * (36 * (beN * beN) + 240 * (beN * d)) :=
    int_mul_nonneg ht3 (by omega)
  have hP_rew : -wf4VecDetHom (2 * beN + 6 * d + tt) beN (5 * d) =
      (80 * (((beN * beN) * (beN * beN)) * beN)
        + 1104 * (((beN * beN) * (beN * beN)) * d)
        + 6274 * (((beN * beN) * beN) * (d * d))
        + 17876 * ((beN * beN) * ((d * d) * d))
        + 19365 * (beN * ((d * d) * (d * d)))
        + 5375 * (((d * d) * (d * d)) * d))
      + tt * (224 * ((beN * beN) * (beN * beN))
        + 2688 * (((beN * beN) * beN) * d)
        + 13763 * ((beN * beN) * (d * d))
        + 35845 * (beN * ((d * d) * d))
        + 55125 * ((d * d) * (d * d)))
      + (tt * tt) * (164 * ((beN * beN) * beN)
        + 1548 * ((beN * beN) * d)
        + 4845 * (beN * (d * d))
        + 6000 * ((d * d) * d))
      + ((tt * tt) * tt) * (36 * (beN * beN) + 240 * (beN * d)) := by
    unfold wf4VecDetHom; grind
  have hS2_rew : 4 * beN ^ 3 + 90 * beN ^ 2 * d + 384 * beN * d ^ 2 + 975 * d ^ 3 =
      4 * ((beN * beN) * beN) + 90 * ((beN * beN) * d)
      + 384 * (beN * (d * d)) + 975 * ((d * d) * d) := by grind
  refine ⟨by omega, by omega, ?_⟩
  intro alN D halN hD hbound
  have ha2 : 0 < alN * alN := int_mul_pos halN halN
  have hD2 : 0 < D * D := int_mul_pos hD hD
  have hD3 : 0 < (D * D) * D := int_mul_pos hD2 hD
  have h52 : 0 < 52 * alN ^ 2 := by
    have : 52 * alN ^ 2 = 52 * (alN * alN) := by grind
    omega
  have h3Da : 0 < 3 * D - alN := by omega
  have h121 : 0 < 121 * D ^ 2 + 36 * alN * (3 * D - alN) := by
    have h1 : 0 < (36 * alN) * (3 * D - alN) := int_mul_pos (by omega) h3Da
    have h2 : 121 * D ^ 2 + 36 * alN * (3 * D - alN) =
        121 * (D * D) + (36 * alN) * (3 * D - alN) := by grind
    omega
  have hb2_pos : 0 < alN * (121 * D ^ 2 + 36 * alN * (3 * D - alN)) := int_mul_pos halN h121
  have hq : 0 < 163 * D ^ 2 - 21 * alN * D - 48 * alN ^ 2 := by
    -- Multiply by 25: 25*(163 D^2 - 21 alN D - 48 alN^2) = 1717 D^2 + 105 D (6D - 5 alN) + 48 (6D - 5 alN)(6D + 5 alN) > 0!
    have hgap : 0 ≤ 6 * D - 5 * alN := by omega
    have hg1 : 0 ≤ D * (6 * D - 5 * alN) := int_mul_nonneg (by omega) hgap
    have hg2 : 0 ≤ (6 * D - 5 * alN) * (6 * D + 5 * alN) := int_mul_nonneg hgap (by omega)
    have h25 : 25 * (163 * D ^ 2 - 21 * alN * D - 48 * alN ^ 2) =
        1717 * (D * D) + 105 * (D * (6 * D - 5 * alN))
        + 48 * ((6 * D - 5 * alN) * (6 * D + 5 * alN)) := by grind
    omega
  have hb1_pos : 0 < 63 * D ^ 3 + alN * (163 * D ^ 2 - 21 * alN * D - 48 * alN ^ 2) := by
    have hprod : 0 < alN * (163 * D ^ 2 - 21 * alN * D - 48 * alN ^ 2) := int_mul_pos halN hq
    have hD3eq : 63 * D ^ 3 = 63 * ((D * D) * D) := by grind
    omega
  exact ⟨h52, hb2_pos, hb1_pos⟩
