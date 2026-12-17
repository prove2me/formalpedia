-- Prove2me | solution 1 for SharpQCap.eq_14
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:29:11.827919+00:00
-- url     : https://prove2.me/submissions/89d026fd-3d5f-475c-98bb-8e66da81d800

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels
import Definitions.hex_74.hex_86.Def_SharpQCap_Codes

open SharpQCap
open WildeQIT
open Filter Topology

theorem solution {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]
    (N : QChannel A' B) : Qcap N ≤ Qdag N ∧ Qdag N ≤ Qexp N := by
  constructor
  · exact le_sSup ⟨0, le_refl _, by norm_num, rfl⟩
  · apply le_sInf
    rintro x ⟨r, hr, rfl⟩
    apply sSup_le
    rintro y ⟨ε, hε0, hε1, rfl⟩
    apply sSup_le
    rintro z ⟨c, hc, rfl⟩
    by_contra hlt'
    have hlt := not_le.mp hlt'
    obtain ⟨x, hrx, hxl⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    have hrx' : r < x := EReal.coe_lt_coe_iff.mp hrx
    obtain ⟨γ, hγ, hF⟩ := hr x hrx'
    have hev := hF c hxl.le
    set ε' : ℝ := (ε + 1) / 2 with hε'
    have hε'lt : ε < ε' := by linarith
    have hε'1 : ε' < 1 := by linarith
    have hε'0 : 0 ≤ ε' := by linarith
    have htend : Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(γ * n))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => -(γ * (n : ℝ))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hγ tendsto_natCast_atTop_atTop)
      exact (tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp h1
    have hpos : (0 : ℝ) < 1 - ε' ^ 2 := by nlinarith
    have hsmall : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (-(γ * (n : ℝ))) < 1 - ε' ^ 2 :=
      htend.eventually (gt_mem_nhds hpos)
    have herr : ∀ᶠ n in atTop, ((ε' : ℝ) : EReal) ≤ ((c.error n : ℝ) : EReal) := by
      filter_upwards [hev, hsmall] with n h1 h2
      rw [EReal.coe_le_coe_iff]
      unfold CodeSeq.error
      apply Real.le_sqrt_of_sq_le
      linarith
    have hle : ((ε' : ℝ) : EReal) ≤ c.limsupError := by
      unfold CodeSeq.limsupError
      exact le_limsup_of_frequently_le' herr.frequently
    have h2 : ((ε' : ℝ) : EReal) ≤ (ε : EReal) := hle.trans hc
    rw [EReal.coe_le_coe_iff] at h2
    linarith
