-- Prove2me | Definitions.hex_f3.hex_a5.Def_WeilConjectures_TraceFormula_LevelSystemComplement
-- name    : WeilConjectures_TraceFormula_LevelSystemComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:45:46.099162+00:00
-- url     : https://prove2.me/theorems/f3a5359b-5c3f-5606-9926-5034bf02e182
-- title:
--   Rational cohomology of a level system and Frobenius
-- statement:
--   For a level system of matrix complexes over $\mathbb Z/\ell^{\nu+1}$, the rational cohomology $\mathbb Q_\ell\otimes H^i$ is identified with the cohomology of the limit complex over $\mathbb Q_\ell$ (`ratEquiv`), compatibly with the Frobenius endomorphisms (`ratEquiv_Hendo`); the alternating trace reduces modulo $\ell^{\nu+1}$ to the level traces (`toZModPow_altTraceZ`).
--
--   **Formalization Note.** A complement to the published file `WeilConjectures_TraceFormula_LevelSystem`, holding declarations of the same source module that the published file lacks.
-- source:
--   Auxiliary material of this formalization (ℓ-adic trace formula), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_4e.hex_65.Def_WeilConjectures_Etale_PadicSystemsComplement
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_5e.hex_c2.Def_WeilConjectures_TraceFormula_MatrixComplexComplement
import Definitions.hex_14.hex_04.Def_WeilConjectures_TraceFormula_LevelSystem

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Rational cohomology of a level system and Frobenius -/

noncomputable section

open CategoryTheory Matrix

namespace WeilConjectures.TraceFormula

open WeilConjectures.Etale

variable {ℓ : ℕ} [Fact ℓ.Prime] {r : ℕ → ℕ}

namespace LevelSystem

variable (S : LevelSystem ℓ r)

lemma ratEquiv_tmul (i : ℕ) (q : ℚ_[ℓ]) (x : S.Cz.H i) :
    S.ratEquiv i (q ⊗ₜ x) = q • S.gQ i x :=
  IsBaseChange.equiv_tmul _ q x

lemma gQ_Hendo (i : ℕ) (x : S.Cz.H i) :
    S.gQ i (MatCx.Hendo S.Φ_endo i x) = MatCx.Hendo S.Φq_endo i (S.gQ i x) :=
  MatCx.Hmap_Hendo (C' := S.Cq) (fun _ ↦ rfl) S.Φ_endo S.Φq_endo (fun _ ↦ rfl) i x

lemma ratEquiv_Hendo (i : ℕ) :
    (S.ratEquiv i).toLinearMap ∘ₗ (MatCx.Hendo S.Φ_endo i).baseChange ℚ_[ℓ] =
      MatCx.Hendo S.Φq_endo i ∘ₗ (S.ratEquiv i).toLinearMap := by
  refine TensorProduct.AlgebraTensorModule.ext fun q x ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearMap.baseChange_tmul, ratEquiv_tmul, map_smul, gQ_Hendo]

theorem toZModPow_altTraceZ (N m ν : ℕ) :
    PadicInt.toZModPow (p := ℓ) (ν + 1) (S.altTraceZ N m) =
      ∑ i ∈ Finset.range (N + 1), (-1) ^ i * Matrix.trace (S.φ ν i ^ m) := by
  rw [altTraceZ, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, map_neg, map_one, AddMonoidHom.map_trace, Matrix.map_pow, Φ_map]

end LevelSystem

end WeilConjectures.TraceFormula


