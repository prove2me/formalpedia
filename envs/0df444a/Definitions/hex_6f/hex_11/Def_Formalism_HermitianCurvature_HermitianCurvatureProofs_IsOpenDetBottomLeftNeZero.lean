-- Prove2me | Definitions.hex_6f.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDetBottomLeftNeZero
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDetBottomLeftNeZero
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:02:07.106978+00:00
-- url     : https://prove2.me/theorems/6f11aa99-4d2c-5429-b15a-406fea010166
-- title:
--   Is Open Det Bottom Left Ne Zero
-- statement:
--   Definitions and structural lemmas for Is Open Det Bottom Left Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsOpenDetBottomLeftNeZero.lean

import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.PBI
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.FourierDecayAlt.P.Ux3 Formalism.FourierDecayAlt.P.PBI.Sm
open scoped ComplexConjugate
noncomputable section
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
section msgen
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {m n : Type*} [Fintype m] [Fintype n]
end msgen
section chart
variable {k j ρ : ℕ}
def bk11 (M : B.Mat k (j + ρ)) : Matrix (Fin j) (Fin j) ℂ :=
  M.submatrix (fun a => eB k j ρ (Sum.inl (Sum.inl a))) (fun b => eB k j ρ (Sum.inl (Sum.inl b)))
def bk21 (M : B.Mat k (j + ρ)) : Matrix (Fin (2 * ρ + k + 1)) (Fin j) ℂ :=
  M.submatrix (fun a => eB k j ρ (Sum.inl (Sum.inr a))) (fun b => eB k j ρ (Sum.inl (Sum.inl b)))
def bk22 (M : B.Mat k (j + ρ)) : B.Mat k ρ :=
  M.submatrix (fun a => eB k j ρ (Sum.inl (Sum.inr a))) (fun b => eB k j ρ (Sum.inl (Sum.inr b)))
def bk31 (M : B.Mat k (j + ρ)) : Matrix (Fin j) (Fin j) ℂ :=
  M.submatrix (fun a => eB k j ρ (Sum.inr a)) (fun b => eB k j ρ (Sum.inl (Sum.inl b)))
def bk32 (M : B.Mat k (j + ρ)) : Matrix (Fin j) (Fin (2 * ρ + k + 1)) ℂ :=
  M.submatrix (fun a => eB k j ρ (Sum.inr a)) (fun b => eB k j ρ (Sum.inl (Sum.inr b)))
def bk33 (M : B.Mat k (j + ρ)) : Matrix (Fin j) (Fin j) ℂ :=
  M.submatrix (fun a => eB k j ρ (Sum.inr a)) (fun b => eB k j ρ (Sum.inr b))
def chC (M : B.Mat k (j + ρ)) : Matrix (Fin (2 * ρ + k + 1)) (Fin j) ℂ := -(bk21 M * (bk31 M)⁻¹)
def chS (M : B.Mat k (j + ρ)) : Matrix (Fin j) (Fin j) ℂ :=
  G.wMat j * (-(G.wMat j * (chC M)ᴴ * Hpk k ρ) * chC M - bk11 M * (bk31 M)⁻¹) +
    (1 / 2 : ℂ) • ((chC M)ᴴ * Hpk k ρ * chC M)
def chC' (M : B.Mat k (j + ρ)) : Matrix (Fin (2 * ρ + k + 1)) (Fin j) ℂ :=
  -(Hpk k ρ * ((bk31 M)⁻¹ * bk32 M)ᴴ * G.wMat j)
def chS' (M : B.Mat k (j + ρ)) : Matrix (Fin j) (Fin j) ℂ :=
  G.wMat j * ((bk31 M)⁻¹ * bk33 M) + (1 / 2 : ℂ) • ((chC' M)ᴴ * Hpk k ρ * chC' M)
def chX (M : B.Mat k (j + ρ)) : RC k j ρ := (Matrix.of.symm (chC M), skewCoords (chS M))
def chX' (M : B.Mat k (j + ρ)) : RC k j ρ := (Matrix.of.symm (chC' M), skewCoords (chS' M))
def chZ (M : B.Mat k (j + ρ)) : Matrix (Fin j) (Fin j) ℂ := G.wMat j * bk31 M
def chMu (M : B.Mat k (j + ρ)) : B.Mat k ρ := bk22 (Rn k j ρ (chX M) * M * (Rn k j ρ (chX' M))⁻¹)
def chart (y : Mt k (j + ρ)) : (RC k j ρ × RC k j ρ) × ((Fin j → Fin j → ℂ) × Mt k ρ) :=
  ((chX (Matrix.of y), chX' (Matrix.of y)), (Matrix.of.symm (chZ (Matrix.of y)), Matrix.of.symm (chMu (Matrix.of y))))
end chart
section smooth
variable {k j ρ : ℕ}
end smooth
section ident
variable {k j ρ : ℕ}
section blocks
variable (A11 : Matrix (Fin j) (Fin j) ℂ) (A12 : Matrix (Fin j) (Fin (2 * ρ + k + 1)) ℂ) (A13 : Matrix (Fin j) (Fin j) ℂ)
  (A21 : Matrix (Fin (2 * ρ + k + 1)) (Fin j) ℂ) (A22 : B.Mat k ρ) (A23 : Matrix (Fin (2 * ρ + k + 1)) (Fin j) ℂ)
  (A31 : Matrix (Fin j) (Fin j) ℂ) (A32 : Matrix (Fin j) (Fin (2 * ρ + k + 1)) ℂ) (A33 : Matrix (Fin j) (Fin j) ℂ)
end blocks
end ident
end
end Formalism.FourierDecayAlt.P.PBI
namespace Formalism.FourierDecayAlt.P
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
end Formalism.FourierDecayAlt.P


