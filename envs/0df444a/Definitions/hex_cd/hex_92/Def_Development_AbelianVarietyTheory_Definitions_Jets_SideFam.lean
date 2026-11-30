-- Prove2me | Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
-- name    : Development_AbelianVarietyTheory_Definitions_Jets_SideFam
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T04:23:00.508636+00:00
-- url     : https://prove2.me/theorems/cd92d270-422f-59db-b119-5a573bd598cb
-- title:
--   Side Fam
-- statement:
--   Definitions and structural lemmas for Side Fam, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Jets/SideFam.lean

import Mathlib
import Definitions.hex_b6.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPrAlt
import Definitions.hex_ef.hex_9f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeries__DSExist_a6dd32cbfb035a07
import Definitions.hex_0d.hex_16.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeries__Zuckerman_6aed16b9d2c0b045
import Definitions.hex_7d.hex_13.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeries__Poulsen_b54a5a55a6942064
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_36.hex_bc.Def_Formalism_PeriodIntegrals_LowCyc
import Definitions.hex_f4.hex_49.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__SubmatrixMemUJsetIff_2a19d0d76c348cec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
namespace BranchingSupport
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
def Hyps : Prop :=
  ThreeDimData.Inputs ∧ PI.SmoothCyc ∧ PI.DSInfCharCap.DSInfCharCap ∧ DSExist ∧ Zuckerman ∧ Poulsen ∧
    GlobalTheory.FormalDegree.HarishChandra
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
def eZ {n : ℕ} (I : Finset (Fin n)) : Fin n → ℤ := fun i => if i ∈ I then 1 else 0
def n1 {n : ℕ} (x : Fin n → ℤ) : ℕ := ∑ i, (x i).natAbs
def IsCoef {k r : ℕ} (R : Rep k r) (l : R.H → Wp) (l' : R.H → Wq) (F : Mx k r → (Wq →L[ℂ] Wp)) (s : ℂ) : Prop :=
  ∃ (m : ℕ) (x y : Fin m → R.H) (X : Fin m → (Wq →L[ℂ] Wp)), (∀ i, x i ∈ R.TK ∧ y i ∈ R.TK) ∧
    (∀ g ∈ GG k r, F g = ∑ i, ⟪x i, R.σ g (y i)⟫_ℂ • X i) ∧ s = ∑ i, ⟪l (x i), X i (l' (y i))⟫_ℂ
def Hsq (r : ℕ) (T b : ℝ) : ℝ := max 1 T * b ^ (20 * (r + 1))
def SideFam {k r : ℕ} [CompleteSpace Wp] (z : Fin (2 * r + k + 1) → ℂ) (π : Mx k r → (Wp →L[ℂ] Wp))
    (μW μN μG : Measure (Formalism.QuantumDeterminants.Mt k r)) (q0 : ℕ) (R : (Fin (2 * r + k + 1) → ℤ) → Rep k r)
    (l : ∀ ν, (R ν).H → Wp) (dg : (Fin (2 * r + k + 1) → ℤ) → ℝ) : Prop :=
  ∀ ν, n1 ν ≤ q0 → IsBeL (R ν) z π μW μN (l ν) ∧ 0 < dg ν ∧
    ∀ w, w ≠ 0 → PI.BesselPeriodGGP.fdegH μG (R ν).σ w = dg ν
def Setup {k r : ℕ} [CompleteSpace Wp] (lam : Fin (2 * r + k + 1) → ℝ) (u : ℕ → ℝ) (b bv ga h : ℝ) (q0 : ℕ)
    (z : Fin (2 * r + k + 1) → ℂ) (π : Mx k r → (Wp →L[ℂ] Wp)) (μW μN μG νq : Measure (Formalism.QuantumDeterminants.Mt k r))
    (R : (Fin (2 * r + k + 1) → ℤ) → Rep k r) (l : ∀ ν, (R ν).H → Wp) (dg : (Fin (2 * r + k + 1) → ℤ) → ℝ) : Prop :=
  Num k r lam u b bv ga h q0 ∧ IsFam lam q0 R ∧ SideG k r z π u μW μN μG νq ∧ SideFam z π μW μN μG q0 R l dg
end BranchingSupport


