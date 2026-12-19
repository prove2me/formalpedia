-- Prove2me | Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
-- name    : CVQKD_Discrete_InverseCompression
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:32:50.166243+00:00
-- url     : https://prove2.me/theorems/1a2185e6-2490-5bd2-b5e4-22827dd99cd4
-- title:
--   CVQKD definitions for Discrete / InverseCompression
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.InverseCompression` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Exact compression of the full inverse to an arbitrary number cutoff. The inverse is only specified on the range of the number embedding. Specifically, it provides `Levels`, `inverseFactor`, `inverseLift`, `levelMatrix`, `levelMatrix_adjoint_unit`, `levelMatrix_apply`, `levelMatrix_unit`, `levels_ext`, `modeColumns`, `modeColumns_unit`, and 6 further auxiliary declarations (16 declarations in total).
--
--   Mathematically, these definitions belong to the formalized continuous-variable quantum key distribution infrastructure layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.InverseCompression` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/InverseCompression.lean#L15-L92

import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_14.hex_6f.Def_CVQKD_Discrete_InverseColumns
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation

/-! Exact compression of the full inverse to an arbitrary number cutoff.
The inverse is only specified on the range of the number embedding. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
namespace CVQKD.Discrete

open ContinuousLinearMap

abbrev Levels (m : ℕ) := EuclideanSpace ℂ (Fin m)

def unitLevel {m : ℕ} (j : Fin m) : Levels m := EuclideanSpace.single j 1

theorem levels_ext {m : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {A B : Levels m →L[ℂ] H} (h : ∀ j, A (unitLevel j) = B (unitLevel j)) : A = B := by
  apply ContinuousLinearMap.ext
  intro x
  rw [← (EuclideanSpace.basisFun (Fin m) ℂ).sum_repr x]
  unfold unitLevel at h
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_apply, h]

def modeColumns {m : ℕ} (v : Fin m → Mode) : Levels m →L[ℂ] Mode :=
  ∑ j : Fin m, rankOne ℂ (v j) (unitLevel j)

theorem modeColumns_unit {m : ℕ} (v : Fin m → Mode) (j : Fin m) :
    modeColumns v (unitLevel j) = v j := by
  simp [modeColumns, rankOne_apply, unitLevel,
    EuclideanSpace.inner_single_left, ite_smul]

def numberEmbed (m : ℕ) : Levels m →L[ℂ] Mode :=
  modeColumns (fun j => oneModeBasis j.val)

def numberExtract (m : ℕ) : Mode →L[ℂ] Levels m := adjoint (numberEmbed m)

theorem numberEmbed_unit {m : ℕ} (j : Fin m) :
    numberEmbed m (unitLevel j) = oneModeBasis j.val := modeColumns_unit _ j

theorem numberExtract_apply {m : ℕ} (v : Mode) (i : Fin m) :
    numberExtract m v i = inner ℂ (oneModeBasis i.val) v := by
  rw [← numberEmbed_unit i, ← adjoint_inner_right, ← numberExtract]
  simp only [unitLevel, EuclideanSpace.inner_single_left, map_one, one_mul]

theorem numberExtract_embed (m : ℕ) :
    (numberExtract m).comp (numberEmbed m) = ContinuousLinearMap.id ℂ (Levels m) := by
  apply levels_ext
  intro j
  apply PiLp.ext
  intro i
  rw [comp_apply, numberEmbed_unit, numberExtract_apply, oneModeBasis_inner, id_apply]
  simp [unitLevel, Fin.val_inj]

def inverseLift (m : ℕ) (d : ℝ) (w : ℂ) (g : ℝ) : Levels m →L[ℂ] Mode :=
  modeColumns (fun j => inverseKet d w g j.val)

def levelMatrix {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) : Levels m →L[ℂ] Levels m :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin m) M

theorem levelMatrix_apply {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (x : Levels m) (i : Fin m) :
    levelMatrix M x i = ∑ j : Fin m, M i j * x j := rfl

theorem levelMatrix_unit {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    levelMatrix M (unitLevel j) i = M i j := by
  simp [levelMatrix_apply, unitLevel]

theorem levelMatrix_adjoint_unit {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (j k : Fin m) :
    adjoint (levelMatrix M) (unitLevel j) k = conj (M j k) := by
  have he := adjoint_inner_right (levelMatrix M) (unitLevel k) (unitLevel j)
  simp only [unitLevel, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    map_one, one_mul] at he
  exact he.trans (congrArg (conj : ℂ → ℂ) (levelMatrix_unit M j k))

/-- The jth column has diagonal weight d^((j+1)/2) times the coefficients of
exp(-w b†) applied to the jth number ket. -/
def inverseFactor (m : ℕ) (d : ℝ) (w : ℂ) : Levels m →L[ℂ] Levels m :=
  levelMatrix (fun i j => factorEntry d w i.val j.val)

end CVQKD.Discrete


