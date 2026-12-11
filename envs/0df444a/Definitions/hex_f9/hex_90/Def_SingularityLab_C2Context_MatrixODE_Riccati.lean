-- Prove2me | Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
-- name    : SingularityLab_C2Context_MatrixODE_Riccati
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:01:32.684291+00:00
-- url     : https://prove2.me/theorems/f990475b-bf98-52da-9c8b-a319729c1cc0
-- title:
--   Matrix expansion tensor and its trace
-- statement:
--   For real $d\times d$ matrices $A$ and $P$, define the expansion matrix and its trace by
--   $$B(A,P)=P A^{-1},\qquad \theta(A,P)=\operatorname{tr}(B(A,P)).$$
--   The matrix inverse is Lean's total inverse operation; an interpretation as a logarithmic derivative uses separate nonsingularity and differential hypotheses.
--
--   These definitions supply the matrix-valued and scalar expansion quantities used in the geometric Jacobi interfaces.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/MatrixODE/Riccati.lean, retained declarations within lines 29–33. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/MatrixODE/Riccati.lean#L29-L33. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology

variable {d : ℕ}

/-- Expansion tensor `B = P A⁻¹`. -/
noncomputable def expTensor (A P : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := P * A⁻¹

/-- Expansion `θ = tr B`. -/
noncomputable def theta (A P : Matrix (Fin d) (Fin d) ℝ) : ℝ := (expTensor A P).trace









variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {t : ℝ}



























end SingularityLab.MatrixODE


