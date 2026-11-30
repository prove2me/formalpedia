-- Prove2me | solution 1 for SurgeryInduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:25:30.977286+00:00
-- url     : https://prove2.me/submissions/afc2b66a-d030-40ed-b2c8-77e104ca60a8

import Definitions.hex_a5.hex_eb.Def_Tablet_GeodesicPairing
import Definitions.hex_42.hex_ff.Def_Tablet_Curve
import Definitions.hex_fd.hex_d4.Def_Tablet_IsClosedCurve
import Definitions.hex_78.hex_04.Def_Tablet_IsPiecewiseGeodesic
import Definitions.hex_b1.hex_8a.Def_Tablet_IsDeltaEpsN
import Definitions.hex_65.hex_91.Def_Tablet_IsLSI
import Definitions.hex_8e.hex_d5.Def_Tablet_Form1
import Definitions.hex_e1.hex_cf.Def_Tablet_curveCurrent
import Definitions.hex_7d.hex_8e.Def_Tablet_morreyNorm
import Definitions.hex_4c.hex_c2.Def_Tablet_curveMeasure
import Definitions.hex_ea.hex_f5.Def_Tablet_smallPieceCount
import Definitions.hex_9a.hex_a3.Def_Tablet_surgeryPotential
import Definitions.hex_5d.hex_b7.Def_Tablet_CutTypeI
import Definitions.hex_b0.hex_44.Def_Tablet_CutTypeII
import Definitions.hex_fe.hex_b1.Def_Tablet_FullBallLem
import Definitions.hex_e3.hex_d9.Def_Tablet_SurgeryStepTypeI
import Definitions.hex_78.hex_32.Def_Tablet_SurgeryStepTypeII
import Definitions.hex_2c.hex_5e.Def_Tablet_SurgeryInduction
import Theorems.hex_25.hex_95.Thm_CutTypeI
import Theorems.hex_77.hex_aa.Thm_CutTypeII
import Theorems.hex_39.hex_11.Thm_FullBallLem
import Theorems.hex_91.hex_f1.Thm_SurgeryStepTypeI
import Theorems.hex_85.hex_54.Thm_SurgeryStepTypeII


set_option autoImplicit false
open Set ENNReal
theorem _root_.solution {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (GP : GeodesicPairing E) (γ : Curve E) (δ ε : ℝ) (n : ℕ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hn : 0 < n)
    (hclosed : IsClosedCurve γ) (hpg : IsPiecewiseGeodesic γ) :
    ∃ (N : ℕ) (g : Fin N → Curve E), 0 < N ∧
      (∀ j, IsClosedCurve (g j)) ∧ (∀ j, IsPiecewiseGeodesic (g j)) ∧
      (∀ ω : Form1 E, curveCurrent γ ω = ∑ j, curveCurrent (g j) ω) ∧
      (∑ j, (g j).len) ≤ surgeryPotential ε δ n γ.len (smallPieceCount γ δ) ∧
      (∀ j, morreyNorm (curveMeasure (g j)) ≤ ENNReal.ofReal (4 * ε⁻¹ + 2 * n + 10)) := by
-- BODY
  classical
  -- Bookkeeping for the strong induction's envelope: the measure drop plus `0 < n` give both
  -- `B ≠ 0` and `M(η') ≤ B - 1`.
  have arith : ∀ a b m0 m1 B' : ℕ, a + m1 + n ≤ b + m0 → b + m0 ≤ B' →
      a + m1 ≤ B' - 1 ∧ 0 < B' := by
    intro a b m0 m1 B' h1 h2
    omega
  suffices H : ∀ B : ℕ, ∀ η : Curve E, IsClosedCurve η → IsPiecewiseGeodesic η →
      (n + 3) * ⌊η.len / ((1 - ε) * δ)⌋₊ + smallPieceCount η δ ≤ B →
      ∃ (N : ℕ) (g : Fin N → Curve E), 0 < N ∧
        (∀ j, IsClosedCurve (g j)) ∧ (∀ j, IsPiecewiseGeodesic (g j)) ∧
        (∀ ω : Form1 E, curveCurrent η ω = ∑ j, curveCurrent (g j) ω) ∧
        (∑ j, (g j).len) ≤ surgeryPotential ε δ n η.len (smallPieceCount η δ) ∧
        (∀ j, morreyNorm (curveMeasure (g j)) ≤ ENNReal.ofReal (4 * ε⁻¹ + 2 * (n : ℝ) + 10)) by
    exact H _ γ hclosed hpg le_rfl
  intro B
  induction B using Nat.strong_induction_on with
  | _ B ih =>
    intro η hcl hpgη hB
    by_cases hden : IsDeltaEpsN η δ ε n
    · by_cases hlsi : IsLSI η δ ε
      · -- Case (B): the algorithm halts and returns `η` itself.
        refine ⟨1, fun _ => η, one_pos, fun _ => hcl, fun _ => hpgη, ?_, ?_, ?_⟩
        · intro ω
          simp
        · have hAnn : (0:ℝ) ≤ 2 * ε / (1 - ε) + 12 * ε⁻¹ / ((n : ℝ) * (1 - ε)) := by
            have h1e : (0:ℝ) < 1 - ε := by linarith
            have hnR : (0:ℝ) < (n : ℝ) := by exact_mod_cast hn
            positivity
          have hCnn : (0:ℝ) ≤ 4 * ε⁻¹ * δ / (n : ℝ) * (smallPieceCount η δ : ℝ) := by
            have hnR : (0:ℝ) < (n : ℝ) := by exact_mod_cast hn
            positivity
          have hlen0 : (0:ℝ) ≤ η.len := η.len_nonneg
          simp only [surgeryPotential, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            one_smul]
          nlinarith [mul_nonneg hAnn hlen0]
        · intro _
          exact le_trans (FullBallLem η δ ε n hδ hε0 hε1 hden hlsi)
            (ENNReal.ofReal_le_ofReal (by linarith))
      · -- Case (C): a Type I cut.
        obtain ⟨η', d, β, hbd, _hbu, hcur, hcl', hpg', hcld, hpgd, hmor, hlen1, hlen2, hmc⟩ :=
          CutTypeI GP η δ ε n hε0 hε1 hδ hcl hpgη hden hlsi
        obtain ⟨hstep1, hstep2⟩ :=
          SurgeryStepTypeI δ ε n hε0 hε1 hδ hn η.len η'.len d.len β
            (smallPieceCount η δ) (smallPieceCount η' δ) η'.len_nonneg hbd hlen1 hlen2 hmc
        obtain ⟨hdrop, hBpos⟩ := arith _ _ _ _ _ hstep1 hB
        obtain ⟨N', h, hN'pos, hclh, hpgh, hcurh, hlenh, hmorh⟩ :=
          ih (B - 1) (by omega) η' hcl' hpg' hdrop
        refine ⟨N' + 1, Fin.cons (α := fun _ => Curve E) d h, Nat.succ_pos _, ?_, ?_, ?_, ?_, ?_⟩
        · exact fun j => Fin.cases (motive := fun j => IsClosedCurve
            (Fin.cons (α := fun _ => Curve E) d h j))
            (by simpa using hcld) (fun i => by simpa using hclh i) j
        · exact fun j => Fin.cases (motive := fun j => IsPiecewiseGeodesic
            (Fin.cons (α := fun _ => Curve E) d h j))
            (by simpa using hpgd) (fun i => by simpa using hpgh i) j
        · intro ω
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [hcur ω, hcurh ω]
          ring
        · rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          linarith [hlenh]
        · exact fun j => Fin.cases (motive := fun j => morreyNorm
            (curveMeasure (Fin.cons (α := fun _ => Curve E) d h j)) ≤
              ENNReal.ofReal (4 * ε⁻¹ + 2 * (n : ℝ) + 10))
            (by simpa using hmor) (fun i => by simpa using hmorh i) j
    · -- Case (A): a Type II cut.
      obtain ⟨η', d, hcur, hcl', hpg', hcld, hpgd, hmor, hlen1, hlen2, hmc⟩ :=
        CutTypeII GP η δ ε n hε0 hε1 hδ hcl hpgη hden
      obtain ⟨hstep1, hstep2⟩ :=
        SurgeryStepTypeII δ ε n hε0 hε1 hδ hn η.len η'.len d.len
          (smallPieceCount η δ) (smallPieceCount η' δ) hlen1 hlen2 hmc
      obtain ⟨hdrop, hBpos⟩ := arith _ _ _ _ _ hstep1 hB
      obtain ⟨N', h, hN'pos, hclh, hpgh, hcurh, hlenh, hmorh⟩ :=
        ih (B - 1) (by omega) η' hcl' hpg' hdrop
      have hmor' : morreyNorm (curveMeasure d) ≤ ENNReal.ofReal (4 * ε⁻¹ + 2 * (n : ℝ) + 10) :=
        le_trans hmor (ENNReal.ofReal_le_ofReal (by linarith))
      refine ⟨N' + 1, Fin.cons (α := fun _ => Curve E) d h, Nat.succ_pos _, ?_, ?_, ?_, ?_, ?_⟩
      · exact fun j => Fin.cases (motive := fun j => IsClosedCurve
          (Fin.cons (α := fun _ => Curve E) d h j))
          (by simpa using hcld) (fun i => by simpa using hclh i) j
      · exact fun j => Fin.cases (motive := fun j => IsPiecewiseGeodesic
          (Fin.cons (α := fun _ => Curve E) d h j))
          (by simpa using hpgd) (fun i => by simpa using hpgh i) j
      · intro ω
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hcur ω, hcurh ω]
        ring
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        linarith [hlenh]
      · exact fun j => Fin.cases (motive := fun j => morreyNorm
          (curveMeasure (Fin.cons (α := fun _ => Curve E) d h j)) ≤
            ENNReal.ofReal (4 * ε⁻¹ + 2 * (n : ℝ) + 10))
          (by simpa using hmor') (fun i => by simpa using hmorh i) j
