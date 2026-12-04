-- Prove2me | Definitions.hex_04.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSqUnitNormalizationLe
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSqUnitNormalizationLe
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T12:53:50.084598+00:00
-- url     : https://prove2.me/theorems/04e64484-0433-5138-8c3d-4e03364826bc
-- title:
--   Norm Sq Unit Normalization Le
-- statement:
--   Definitions and structural lemmas for Norm Sq Unit Normalization Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormSqUnitNormalizationLe.lean

import Definitions.hex_f8.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellExpansionOfSubadditive
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace LatticeNorms
def eI {n : ℕ} (I : Finset (Fin n)) : Fin n → ℤ := fun i => if i ∈ I then 1 else 0
def N1 {n : ℕ} (x : Fin n → ℤ) : ℕ := ∑ i, (x i).natAbs
def Ninf {n : ℕ} (x : Fin n → ℤ) : ℕ := Finset.univ.sup fun i => (x i).natAbs
open Classical in

def aF {n : ℕ} (S : Finset (Finset (Fin n))) (co : Finset (Fin n) → ℂ) : (Fin n → ℤ) →₀ ℂ :=
  Finsupp.mapDomain eI (Finsupp.onFinset S (fun I => if I ∈ S then co I else 0)
    (fun I hI => by by_contra h'; exact hI (if_neg h')))
end LatticeNorms
section place
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
def scF (p : KB.Pl P Wp Wq) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) : ℝ := (Real.sqrt (TBB.jN2 p F).toReal)⁻¹
def unitF (p : KB.Pl P Wp Wq) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) : B.Mat P.k P.r → (Wq →L[ℂ] Wp) :=
  fun g => ((scF p F : ℝ) : ℂ) • F g
structure PieriExpansionData (P : M.Par) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] where
  n : ℕ
  J : (Fin n → ℤ) → B.Mat P.k P.r → (Wq →L[ℂ] Wp)
  lam : Fin n → ℤ
  tau : (Fin n → ℤ) → Finset (Fin n) → ℂ
  c0 : ℕ
  q0 : ℕ
  H : ℝ
def PieriExpansion (p : KB.Pl P Wp Wq) (d : PieriExpansionData P Wp Wq) : Prop :=
  ∀ μ, LatticeNorms.N1 (μ - d.lam) + d.c0 ≤ d.q0 → ∀ c : Fin (P.r + 1) → ℂ, D.IsLocPt (TBB.bigPt P.r c) (P.r + 1) →
    0 < TBB.Gp p (TBB.bigPt P.r c) →
    (D.ptMatN (TBB.bigPt P.r c) (P.r + 1)).det • p.V (d.J μ) (TBB.bigPt P.r c) =
      ∑ I ∈ powersetCard (P.r + 1) (univ : Finset (Fin d.n)),
        d.tau μ I • p.V (d.J (μ + LatticeNorms.eI I)) (TBB.bigPt P.r c)
def PieriCoefficientBound (d : PieriExpansionData P Wp Wq) : Prop :=
  ∀ μ, LatticeNorms.N1 (μ - d.lam) + d.c0 ≤ d.q0 → ∀ I ∈ powersetCard (P.r + 1) (univ : Finset (Fin d.n)),
    ‖d.tau μ I‖ ≤ d.H ^ (P.r + 1)
def PieriDegreeConditions (p : KB.Pl P Wp Wq) (d : PieriExpansionData P Wp Wq) : Prop :=
  0 < TBB.jN2 p (d.J d.lam) ∧
  (∀ μ, LatticeNorms.N1 (μ - d.lam) ≤ d.q0 → TBB.jN2 p (d.J μ) < ⊤ ∧
    (TBB.jN2 p (d.J μ) = 0 → ∀ c : Fin (P.r + 1) → ℂ, D.IsLocPt (TBB.bigPt P.r c) (P.r + 1) →
      0 < TBB.Gp p (TBB.bigPt P.r c) → p.V (d.J μ) (TBB.bigPt P.r c) = 0)) ∧
  ∀ μ, LatticeNorms.N1 (μ - d.lam) + d.c0 ≤ d.q0 → TBB.jN2 p (d.J μ) ≠ 0 →
    ∀ I ∈ powersetCard (P.r + 1) (univ : Finset (Fin d.n)),
    TBB.jN2 p (d.J (μ + LatticeNorms.eI I)) ≤ ENNReal.ofReal ((Real.exp 1 * d.n) ^ (P.r + 1)) * TBB.jN2 p (d.J μ)
def PieriMeasurability (p : KB.Pl P Wp Wq) (d : PieriExpansionData P Wp Wq) : Prop :=
  ∀ μ, AEMeasurable fun c : Fin (P.r + 1) → ℂ =>
    ENNReal.ofReal (TBB.Ew p (fun _ => 1) (d.J μ) (P.r + 1) [] (TBB.bigPt P.r c))
def pieriExpansionUnitFamily (p : KB.Pl P Wp Wq) (d : PieriExpansionData P Wp Wq) (μ : Fin d.n → ℤ) : B.Mat P.k P.r → (Wq →L[ℂ] Wp) :=
  unitF p (d.J μ)
end place
end
end Formalism.FourierDecayAlt.P.CutBP


