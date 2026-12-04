-- Prove2me | Definitions.hex_b9.hex_f0.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ShiftExists
-- name    : Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ShiftExists
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T13:51:26.127492+00:00
-- url     : https://prove2.me/theorems/b9f05eda-9d4e-5552-a261-062737eaed47
-- title:
--   Shift Exists
-- statement:
--   Definitions and structural lemmas for Shift Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/DiscreteSeriesShifts/ShiftExists.lean

import Definitions.hex_00.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSqLeShifted
import Definitions.hex_54.hex_af.Def_Formalism_HermitianCurvature_StatementU
import Theorems.hex_6a.hex_49.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_pp
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
namespace GlobalTheory.WigSh
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutBP2
def ShiftExists : Prop :=
  ∃ c₃ Cb : ℝ, 0 ≤ Cb ∧ ∀ (P : M.Par) (Wp Wq : Type)
    [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
    (p : KB.Pl P Wp Wq) (l n₀ lp lm : ℕ) (b : ℝ),
    (∀ i ∈ Finset.Icc 1 P.k, P.u i = P.u' i) →
    1 ≤ l → l < P.k → 2 * (n₀ : ℝ) + 1 ≤ P.u' l - P.u' (l + 1) →
    (∀ i ∈ Finset.Icc 1 P.k, |P.u' i| ≤ b) → (n₀ : ℝ) ≤ b → 1 ≤ b →
    1 ≤ lp → lp ≤ P.k → 1 ≤ lm → lm ≤ P.k →
    ∃ (Wqp : Type) (_ : NormedAddCommGroup Wqp) (_ : InnerProductSpace ℂ Wqp) (_ : FiniteDimensional ℂ Wqp)
      (Wqm : Type) (_ : NormedAddCommGroup Wqm) (_ : InnerProductSpace ℂ Wqm) (_ : FiniteDimensional ℂ Wqm)
      (pp : KB.Pl (shP P P.u (Function.update P.u' (l + 1) (P.u' (l + 1) + (n₀ : ℝ)))) Wp Wqp)
      (pm : KB.Pl (shP P P.u (Function.update P.u' l (P.u' l - (n₀ : ℝ)))) Wp Wqm)
      (Ap : B.Mat P.k P.r → (Wqp →L[ℂ] Wq)) (Am : B.Mat P.k P.r → (Wqm →L[ℂ] Wq))
      (ApPt : C.LPt → (Wqp →L[ℂ] Wq)) (AmPt : C.LPt → (Wqm →L[ℂ] Wq)),
      pp.l0 = lp ∧ pm.l0 = lm ∧
      pp.T.base.z = p.T.base.z ∧ pp.T.base.z' = p.T.base.z' ∧ pp.T.base.π = p.T.base.π ∧
      pm.T.base.z = p.T.base.z ∧ pm.T.base.z' = p.T.base.z' ∧ pm.T.base.π = p.T.base.π ∧
      KB.InDDplus2 (shP P P.u (Function.update P.u' (l + 1) (P.u' (l + 1) + (n₀ : ℝ)))) pp.l0 pp.T.base Cb pp.Θ ∧
      KB.InDDplus2 (shP P P.u (Function.update P.u' l (P.u' l - (n₀ : ℝ)))) pm.l0 pm.T.base Cb pm.Θ ∧
      (∃ (t : ℕ) (c : Fin t → B.Mat P.k P.r → ℂ) (L : Fin t → (Wqp →L[ℂ] Wq)),
        (∀ i, U.IsPolyDeg (n₀ * (P.r + 1)) (c i)) ∧ ∀ g, Ap g = ∑ i, c i g • L i) ∧
      (∃ (t : ℕ) (c : Fin t → B.Mat P.k P.r → ℂ) (L : Fin t → (Wqm →L[ℂ] Wq)),
        (∀ i, U.IsPolyDeg (n₀ * (P.r + 1)) (c i)) ∧ ∀ g, Am g = ∑ i, c i g • L i) ∧
      (∀ γ, D.IsLocPt γ (P.r + 1) → 0 < TBB.Gp p γ → ∀ g ∈ B.GV P.k P.r,
        Zhat P.k P.r p.T.base.z p.T.base.z' g = D.ptMatN γ (P.r + 1) → D.IsDFrame p.T.base p.ν' p.m₀ g →
        ApPt γ = Ap g ∧ AmPt γ = Am g) ∧
      ∀ (A₀ : ℝ) (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)),
        c₃ * ((P.r : ℝ) + 1) ^ 2 * ((P.r : ℝ) * ((2 * P.r + P.k + 1 : ℕ) : ℝ) + 1) ≤ A₀ → B.InCC A₀ 1 f →
        AmapsSh p pp pm f Ap Am ApPt AmPt b n₀
end GlobalTheory.WigSh


