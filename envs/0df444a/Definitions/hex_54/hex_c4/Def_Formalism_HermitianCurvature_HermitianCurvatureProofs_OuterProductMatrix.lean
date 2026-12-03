-- Prove2me | Definitions.hex_54.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OuterProductMatrix
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_OuterProductMatrix
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T08:01:36.351985+00:00
-- url     : https://prove2.me/theorems/54c41b44-885d-567c-856d-89bc9a5192e1
-- title:
--   Outer Product Matrix
-- statement:
--   Definitions and structural lemmas for Outer Product Matrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OuterProductMatrix.lean

import Definitions.hex_fd.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LinearFormRadicalRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBH
open Dx2.Split Dx2.SplitM
variable {k j ρ : ℕ}
def splitX (x1 : Fin (2 * (1 + ρ) + k + 1) → Fin j → ℂ) :
    ((Fin j → ℂ) × (Fin (2 * ρ + k + 1) → Fin j → ℂ)) × (Fin j → ℂ) :=
  ((x1 (U.eB k 1 ρ (Sum.inl (Sum.inl 0))), fun v => x1 (U.eB k 1 ρ (Sum.inl (Sum.inr v)))),
    x1 (U.eB k 1 ρ (Sum.inr 0)))
abbrev Bq (k j ρ : ℕ) := ((Fin j → ℂ) × (Fin (2 * ρ + k + 1) → ℂ)) × ℝ
abbrev Fq (k j ρ : ℕ) := ((Fin (2 * ρ + k + 1) → Fin j → ℂ) × (Fin j → ℂ)) × ((G.UT j → ℂ) × (Fin j → ℝ))
def srcQ (z : U.RC k j (1 + ρ) × U.RC k 1 ρ) : Bq k j ρ × Fq k j ρ :=
  (((cb z.1, cy z.2), dy z.2), ((cm z.1, ct z.1), z.1.2))
end Formalism.FourierDecayAlt.P.PBH
namespace Formalism.FourierDecayAlt.P.PBH
open Dx2.Split Dx2.SplitM
variable {k j ρ : ℕ}
def uuQ (cy' : Fin (2 * ρ + k + 1) → ℂ) (cm' : Fin (2 * ρ + k + 1) → Fin j → ℂ) : Fin j → ℂ :=
  Matrix.vecMul (Matrix.vecMul (star cy') (Hpk k ρ)) (Matrix.of cm')
def uuQ' (cy' : Fin (2 * ρ + k + 1) → ℂ) (cm' : Fin (2 * ρ + k + 1) → Fin j → ℂ) : Fin j → ℂ :=
  ((Matrix.of cm')ᴴ * Hpk k ρ) *ᵥ cy'
def outerProductMatrix (b : Bq k j ρ) : Fin (2 * ρ + k + 1) → Fin j → ℂ := fun v a => b.1.2 v * b.1.1 a
def rrQ (b : Bq k j ρ) (cm' : Fin (2 * ρ + k + 1) → Fin j → ℂ) : Fin j → ℂ :=
  -(1 / 2 : ℂ) • uuQ b.1.2 cm' + (Complex.I * (b.2 : ℂ)) • b.1.1
def dltQ (b : Bq k j ρ) (cm' : Fin (2 * ρ + k + 1) → Fin j → ℂ) (ct' : Fin j → ℂ) : Matrix (Fin j) (Fin j) ℂ :=
  (1 / 2 : ℂ) • (Matrix.vecMulVec (star b.1.1) ct' - Matrix.vecMulVec (star ct') b.1.1) +
    (1 / 2 : ℂ) • (Matrix.vecMulVec (uuQ' b.1.2 cm') b.1.1 - (Matrix.vecMulVec (uuQ' b.1.2 cm') b.1.1)ᴴ) +
    (Complex.I * (b.2 : ℂ)) • Matrix.vecMulVec (star b.1.1) b.1.1
def psiQ (b : Bq k j ρ) (f : Fq k j ρ) : Fq k j ρ :=
  ((f.1.1 + outerProductMatrix b, f.1.2 + rrQ b f.1.1),
    (f.2.1 + fun p => dltQ b f.1.1 f.1.2 p.1.1 p.1.2, f.2.2 + fun a => (dltQ b f.1.1 f.1.2 a a).im))
def phiQ (b : Bq k j ρ) : Bq k j ρ := ((-(G.wMat j *ᵥ b.1.1), b.1.2), b.2)
def coreQ (p : Bq k j ρ × Fq k j ρ) : Bq k j ρ × Fq k j ρ := (phiQ p.1, psiQ p.1 p.2)
end Formalism.FourierDecayAlt.P.PBH
namespace Formalism.FourierDecayAlt.P.PBH
open Dx2.Split Dx2.SplitM
variable {k j ρ : ℕ}
def consR {α : Type*} [MeasurableSpace α] (p : (Fin j → α) × α) : Fin (j + 1) → α :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => α) 0).symm (p.2, p.1)
def combF (p : (Fin (2 * ρ + k + 1) → Fin j → ℂ) × (Fin (2 * ρ + k + 1) → ℂ)) :
    Fin (2 * ρ + k + 1) → Fin (j + 1) → ℂ := fun v => consR (p.1 v, p.2 v)
def tgtQ (p : Bq k j ρ × Fq k j ρ) : U.RC k (j + 1) ρ × (Fin 1 → Fin j → ℂ) :=
  ((combF (p.2.1.1, p.1.1.2), (combU (p.2.1.2, p.2.2.1), consR (p.2.2.2, p.1.2))), fun _ => p.1.1.1)
def rearrQ (p : Bq k j ρ × Fq k j ρ) :
    (((Fin (2 * ρ + k + 1) → Fin j → ℂ) × (Fin (2 * ρ + k + 1) → ℂ)) ×
      (((Fin j → ℂ) × (G.UT j → ℂ)) × ((Fin j → ℝ) × ℝ))) × (Fin j → ℂ) :=
  (((p.2.1.1, p.1.1.2), ((p.2.1.2, p.2.2.1), (p.2.2.2, p.1.2))), p.1.1.1)
end Formalism.FourierDecayAlt.P.PBH
namespace Formalism.FourierDecayAlt.P.PBH
open Dx2.Split Dx2.SplitM
variable {k j ρ : ℕ}
end Formalism.FourierDecayAlt.P.PBH


