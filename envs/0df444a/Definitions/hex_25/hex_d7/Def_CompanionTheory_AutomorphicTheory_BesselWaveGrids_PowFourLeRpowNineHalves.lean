-- Prove2me | Definitions.hex_25.hex_d7.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_PowFourLeRpowNineHalves
-- name    : CompanionTheory_AutomorphicTheory_BesselWaveGrids_PowFourLeRpowNineHalves
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T21:33:33.20872+00:00
-- url     : https://prove2.me/theorems/25d7d663-354a-5302-8d01-b0b5d8384a9a
-- title:
--   Pow Four Le Rpow Nine Halves
-- statement:
--   Definitions and structural lemmas for Pow Four Le Rpow Nine Halves, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/PowFourLeRpowNineHalves.lean

import Definitions.hex_07.hex_7d.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_CoefOfOfWsp
import Theorems.hex_77.hex_95.Thm_CompanionTheory_LimBd_Main_gap_of_box
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_b7.hex_eb.Thm_GlobalTheory_HCXi_LeOne_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace CompanionTheory.WaveGrid.WEnd
open MeasureTheory Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.QuantumDeterminants CompanionTheory.WaveGrid CompanionTheory.WaveGrid.SpanBall
open CompanionTheory.WaveGrid.Coef CompanionTheory.WaveGrid.WAt
open CompanionTheory.WaveGrid.MomL (mnr momL)
open CompanionTheory.LimBd.Main (ZuckT ZuckDualT Wsp Box gap_of_box)
open scoped ENNReal
def gapY (k r : ℕ) : ℝ :=
  ((2 * r + 2 : ℕ) : ℝ) ^ ((9 : ℝ) / 2) *
    (((3 * (r + 1) : ℕ) : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ) ^ 2 + ((2 * r + k + 1 : ℕ) : ℝ) ^ 3)
def In91 : Prop :=
  (∀ (k r : ℕ) (lam : Fin (2 * r + k + 1) → ℝ) (u : ℕ → ℝ) (b bv ga h : ℝ) (q0 : ℕ) (R0 : BranchingSupport.Rep k r),
    BranchingSupport.Num k r lam u b bv ga h q0 → R0.IsDS (PI.BesselPeriodGGP.eps48 k r) lam → ∃ R, BranchingSupport.IsFam lam q0 R) ∧
  ∀ C : ℝ, 0 ≤ C → ∀ (P : M.Par) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
    (p : KB.Pl P Wp Wq) (lam : Fin (2 * P.r + P.k + 1) → ℝ) (b bv ga h : ℝ) (q0 : ℕ),
    BranchingSupport.Num P.k P.r lam P.u b bv ga h q0 → BranchingSupport.Num P.k P.r lam P.u' b bv ga h q0 →
    P.T ≤ b ^ (C * ((2 * P.r + 2 : ℕ) : ℝ)) → P.T' ≤ b ^ (C * ((2 * P.r + 2 : ℕ) : ℝ)) →
    ∀ (a : ℕ) (R0 : BranchingSupport.Rep P.k P.r) (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)), BallW.CoefOf R0 f →
    (∀ ν₀ : Fin (2 * P.r + P.k + 1) → ℤ, BranchingSupport.n1 ν₀ + (P.r + 1) * a + (P.r + 1) * (P.r + 2) ≤ q0 →
      R0.IsDS (PI.BesselPeriodGGP.eps48 P.k P.r) (fun s => lam s + (ν₀ s : ℝ)) → BigCellDerivativeExpansion p f b (C / 2 + 6) a) ∧
    ∀ (j : ℕ) (hj : j ≤ P.r), (P.r + 1) * a + (P.r + 1) * (P.r + 2) ≤ q0 →
      R0.IsDS (PI.BesselPeriodGGP.eps48 P.k P.r) lam →
      momL p f hj a ≤ ENNReal.ofReal (b ^ ((C + 12) * ((2 * P.r + 2 : ℕ) : ℝ) ^ 2 * a)) * TBB.jN2 p f
def WBp (Cb : ℝ) : Prop :=
  ∀ C Ca : ℝ, 0 ≤ C → ∃ C₅ Cg₀ : ℝ, 0 ≤ C₅ ∧ ∀ Cg : ℝ, Cg₀ ≤ Cg → ∀ (P : M.Par) (Wp Wq : Type) [NormedAddCommGroup Wp]
    [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
    [FiniteDimensional ℂ Wq] [CompleteSpace Wp] (p : KB.Pl P Wp Wq) (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp))
    (lam : Fin (2 * P.r + P.k + 1) → ℝ) (b bv : ℝ) (j : ℕ) (hj : j ≤ P.r) (a : ℕ),
    KFinDSCoef (PI.BesselPeriodGGP.eps48 P.k P.r) lam f → HypType P.k P.r lam P.u b → HypType P.k P.r lam P.u' b →
    (∀ s : Fin (2 * P.r + P.k + 1), s.val + 1 < P.k → 0 ≤ lam s ∧ lam s ≤ bv / 8) →
    (∀ s : Fin (2 * P.r + P.k + 1), P.k ≤ s.val + 1 → -2 * bv ≤ lam s ∧ lam s ≤ -bv) → (∀ s, |lam s| ≤ b) →
    Cg * ((2 * P.r + P.k + 1 : ℕ) : ℝ) ^ 7 ≤ bv →
    (∀ s s', s < s' → Cg * ((2 * P.r + 2 : ℕ) : ℝ) ^ 4 ≤ lam s - lam s') →
    GapAtLeast (PI.BesselPeriodGGP.eps48 P.k P.r) lam (Cg * gapY P.k P.r) → ThreeDimData.GapOK P.k P.r (Cg * gapY P.k P.r / 4) →
    1 ≤ P.T → 1 ≤ P.T' → P.T ≤ b ^ (C * ((2 * P.r + 2 : ℕ) : ℝ)) → P.T' ≤ b ^ (C * ((2 * P.r + 2 : ℕ) : ℝ)) →
    ((30 * ((P.r : ℝ) + 1) ^ 2 + 6 ≤ |P.u p.l0 - P.u' p.l0| ∧ KB.InDDplus2 P p.l0 p.T.base Cb p.Θ) ∨
      (P.u = P.u' ∧ ∃ l, 1 ≤ l ∧ l < P.k ∧ 2 * (30 * ((P.r : ℝ) + 1) ^ 2 + 6) + 1 ≤ P.u l - P.u (l + 1))) →
    (a : ℝ) ≤ Ca * ((2 * P.r + 2 : ℕ) : ℝ) ^ 3 →
    ∀ γ, D.IsLocPt γ (P.r + 1) → 0 < TBB.Gp p γ →
      ENNReal.ofReal (‖mnr hj γ‖ ^ (2 * a) * TBB.Ew p (fun _ => 1) f (P.r + 1) [] γ) ≤
        ENNReal.ofReal (b ^ (C₅ * ((2 * P.r + 2 : ℕ) : ℝ) ^ 5) * max 1 (1 / TBB.Gp p γ) ^ (40 * (P.r + 1) ^ 2)) *
          TBB.jN2 p f
end CompanionTheory.WaveGrid.WEnd


