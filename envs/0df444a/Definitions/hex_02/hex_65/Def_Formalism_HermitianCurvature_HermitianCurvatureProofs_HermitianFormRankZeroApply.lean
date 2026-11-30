-- Prove2me | Definitions.hex_02.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T09:43:33.983739+00:00
-- url     : https://prove2.me/theorems/026520ba-735d-4cd1-b418-f0841c7d17f1
-- title:
--   Hermitian Form Rank Zero Apply
-- statement:
--   Definitions and structural lemmas for Hermitian Form Rank Zero Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianFormRankZeroApply.lean

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_bf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShearMeasurability
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.FourierDecayAlt.P.Ux2
open scoped ComplexConjugate
noncomputable section
section law
variable {k j ρ : ℕ}
def skc (M : Matrix (Fin j) (Fin j) ℂ) : (G.UT j → ℂ) × (Fin j → ℝ) :=
  (fun p => M p.1.1 p.1.2, fun a => (M a a).im)
def kap (c1 c2 : Matrix (Fin (2 * ρ + k + 1)) (Fin j) ℂ) : (G.UT j → ℂ) × (Fin j → ℝ) :=
  skc ((1 / 2 : ℂ) • (c2ᴴ * Hpk k ρ * c1 - c1ᴴ * Hpk k ρ * c2))
def mulC (x1 x2 : RC k j ρ) : RC k j ρ :=
  (x1.1 + x2.1, x1.2 + x2.2 + kap (Matrix.of x1.1) (Matrix.of x2.1))
end law
section n0
variable {k r : ℕ}
def yb (y : Fin (2 * r + k + 1) → ℂ) (v : Fin (2 * 0 + k + 1)) : ℂ := y (eB k r 0 (Sum.inl (Sum.inr v)))
def a12 (x : RC k r 0) : Matrix (Fin r) (Fin (2 * 0 + k + 1)) ℂ := -(G.wMat r * (Matrix.of x.1)ᴴ * Hpk k 0)
end n0
section coords
variable {k r : ℕ}
def hb (z : Fin (2 * r + k + 1) → ℂ) : Fin (2 * 0 + k + 1) → ℂ := Hpk k 0 *ᵥ yb z
def lastRow (z : Fin (2 * r + k + 1) → ℂ) (c : Fin (2 * 0 + k) → Fin r → ℂ) (a : Fin r) : ℂ :=
  -(∑ i, c i a * conj (hb z i.castSucc)) / conj (hb z (Fin.last (2 * 0 + k)))
def extC (z : Fin (2 * r + k + 1) → ℂ) (c : Fin (2 * 0 + k) → Fin r → ℂ) : Fin (2 * 0 + k + 1) → Fin r → ℂ :=
  fun v a => Fin.lastCases (lastRow z c a) (fun i => c i a) v
def Cstr (z : Fin (2 * r + k + 1) → ℂ) (c : Fin (2 * 0 + k + 1) → Fin r → ℂ) : Prop :=
  (Matrix.of c)ᴴ *ᵥ hb z = 0
end coords
section param
variable {k r : ℕ}
abbrev X0 (k r : ℕ) : Type := (Fin (2 * 0 + k) → Fin r → ℂ) × ((G.UT r → ℂ) × (Fin r → ℝ))
def embX (z : Fin (2 * r + k + 1) → ℂ) (x : X0 k r) : RC k r 0 := (extC z x.1, x.2)
def E (z : Fin (2 * r + k + 1) → ℂ) (x : X0 k r) : B.Mat k r := Rn k r 0 (embX z x)
def mulX (z : Fin (2 * r + k + 1) → ℂ) (x1 x2 : X0 k r) : X0 k r :=
  (x1.1 + x2.1, x1.2 + x2.2 + kap (Matrix.of (extC z x1.1)) (Matrix.of (extC z x2.1)))
end param
section haar
variable {k r : ℕ}
instance instHaarQ : (volume : Measure ((G.UT r → ℂ) × (Fin r → ℝ))).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
instance instHaarC : (volume : Measure (Fin (2 * 0 + k) → Fin r → ℂ)).IsAddHaarMeasure :=
  Measure.instIsAddHaarMeasureForallVolumeOfMeasurableAddOfSigmaFinite
instance instIsAddHaarCoordinates : (volume : Measure (X0 k r)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
def Et (z : Fin (2 * r + k + 1) → ℂ) (x : X0 k r) : Mt k r := Matrix.of.symm (E z x)
def cOf (M : Mt k r) : Matrix (Fin (2 * 0 + k + 1)) (Fin r) ℂ :=
  Matrix.of fun v a => M (eB k r 0 (Sum.inl (Sum.inr v))) (eB k r 0 (Sum.inr a))
def sOf (M : Mt k r) : Matrix (Fin r) (Fin r) ℂ :=
  G.wMat r * (Matrix.of fun a b => M (eB k r 0 (Sum.inl (Sum.inl a))) (eB k r 0 (Sum.inr b))) +
    (1 / 2 : ℂ) • ((cOf M)ᴴ * Hpk k 0 * cOf M)
def Rd (M : Mt k r) : X0 k r := (fun i a => cOf M i.castSucc a, skc (sOf M))
def mu0 (z : Fin (2 * r + k + 1) → ℂ) : Measure (Mt k r) := (volume : Measure (X0 k r)).map (Et z)
end haar
end
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
section disint
variable {k r : ℕ}
def mXa (k r : ℕ) (vX : Matrix (Fin r) (Fin r) ℂ) : B.Mat k r := fun i j =>
  if hi : i.val < r then (if hj : j.val < r then vX ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0)
  else if hi' : r + k < i.val then
    (if hj' : r + k < j.val then (vXᴴ).adjugate ⟨2 * r + k - i.val, by omega⟩ ⟨2 * r + k - j.val, by omega⟩ else 0)
  else if i = j then 1 else 0
end disint
section disint2
variable {k r : ℕ}
def Phi (z : Fin (2 * r + k + 1) → ℂ) (p : (G.UT (r + 1) → ℂ) × Mt k r) : Mt k r :=
  Matrix.of.symm (C2.tauM k r z (G.upper p.1) * Matrix.of p.2)
def bC (z : Fin (2 * r + k + 1) → ℂ) (a : B.Mat k r) (u : G.UT (r + 1) → ℂ) : B.Mat k r :=
  Hpk k r * (C2.tauM k r z (C2.uMap k r z a * G.upper u))ᴴ * Hpk k r * a * C2.tauM k r z (G.upper u)
end disint2
end
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration
end Formalism.FourierDecayAlt.P.StabilizerDisintegration


