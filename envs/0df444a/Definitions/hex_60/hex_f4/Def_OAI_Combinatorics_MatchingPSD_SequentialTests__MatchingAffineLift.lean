-- Prove2me | Definitions.hex_60.hex_f4.Def_OAI_Combinatorics_MatchingPSD_SequentialTests__MatchingAffineLift
-- name    : OAI_Combinatorics_MatchingPSD_SequentialTests__MatchingAffineLift
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-18T13:46:13.100723+00:00
-- url     : https://prove2.me/theorems/60f435c8-a707-4d48-88c5-50fd3a73888e
-- title:
--   Ordered products of two-outcome test matrices along a bit string
-- statement:
--   This file defines the ordered product of a sequence of matrices selected by a bit string.
--
--   Let $R$ be a finite index set and $q\in\mathbb{N}$. Suppose that for every $i\in\{0,\dots,q-1\}$ and every bit $b\in\{\mathrm{false},\mathrm{true}\}$ a real $R\times R$ matrix $F_i(b)$ is given. For a bit string $y=(y_0,\dots,y_{q-1})$ the *sequential product* is
--   $$
--   S_F(y)=F_0(y_0)\,F_1(y_1)\cdots F_{q-1}(y_{q-1})\in\mathbb{R}^{R\times R},
--   $$
--   with $S_F(y)=I$, the identity matrix, when $q=0$. Equivalently $S_F(y)=F_0(y_0)\,S_{F'}(y')$, where $F'$ and $y'$ are obtained by deleting the index $0$ and shifting the remaining indices down by one.
--
--   In the decoding step of the lower bound, $F_i(\mathrm{false})$ and $F_i(\mathrm{true})$ are the two outcomes of a binary test for the $i$-th bit, i.e. positive semidefinite matrices with $F_i(\mathrm{false})+F_i(\mathrm{true})\le I$. The product $S_F(y)$ models running the $q$ tests one after the other and reading the answer $y$. Separate lemmas show that $\sum_y S_F(y)^{\mathsf T}S_F(y)\le I$ and that $S_F(y)$ is close to the identity on states that pass every test with high probability; together these force $|R|\ge 2^q/2$.
--
--   **Formalization Note** The product is `sequentialProduct`, defined by recursion on $q$ using `Fin.tail`; bits are Lean `Bool`s and the matrices are `Matrix R R ℝ` with `R` a `Fintype` with decidable equality.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/MatchingPSD/SequentialTests.lean

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/MatchingPSD/SequentialTests.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the MatchingAffineLift mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_0e.hex_90.Def_MatchingAffineLift
import Definitions.hex_93.hex_b2.Def_OAI_Combinatorics_MatchingPSD_PSDEvaluation
import Definitions.hex_74.hex_ec.Def_OAI_Combinatorics_MatchingPSD_Model
import Definitions.hex_81.hex_20.Def_OAI_Combinatorics_MatchingPSD_EdgeProducts__MatchingAffineLift
import Definitions.hex_b4.hex_e8.Def_OAI_Combinatorics_MatchingPSD_Pairings__MatchingAffineLift
import Definitions.hex_90.hex_a6.Def_OAI_Combinatorics_MatchingPSD_RepresentationDimension__MatchingAffineLift
import Definitions.hex_33.hex_14.Def_OAI_Combinatorics_MatchingPSD_ColoringCounts__MatchingAffineLift
import Definitions.hex_58.hex_9b.Def_OAI_Combinatorics_MatchingPSD_TransitionMatrices__MatchingAffineLift
import Definitions.hex_dd.hex_a1.Def_OAI_Combinatorics_MatchingPSD_TensorBounds__MatchingAffineLift
import Definitions.hex_eb.hex_8c.Def_OAI_Combinatorics_MatchingPSD_TypeProbabilities__MatchingAffineLift
import Definitions.hex_e6.hex_2b.Def_OAI_Combinatorics_MatchingPSD_TableMoments__MatchingAffineLift
import Definitions.hex_c4.hex_8c.Def_OAI_Combinatorics_MatchingPSD_IncidenceKernels__MatchingAffineLift
import Definitions.hex_12.hex_e7.Def_OAI_Combinatorics_MatchingPSD_MatchingIncidence__MatchingAffineLift
import Definitions.hex_3f.hex_66.Def_OAI_Combinatorics_MatchingPSD_SpectralContraction__MatchingAffineLift
import Definitions.hex_24.hex_7f.Def_OAI_Combinatorics_MatchingPSD_EquivariantCompression__MatchingAffineLift
import Definitions.hex_58.hex_8b.Def_OAI_Combinatorics_MatchingPSD_PolynomialSpaces__MatchingAffineLift
import Definitions.hex_7f.hex_42.Def_OAI_Combinatorics_MatchingPSD_FiberAverages__MatchingAffineLift
import Definitions.hex_10.hex_37.Def_OAI_Combinatorics_MatchingPSD_ScalarSmoothing__MatchingAffineLift
import Definitions.hex_6e.hex_5b.Def_OAI_Combinatorics_MatchingPSD_EdgeMonomials__MatchingAffineLift
import Definitions.hex_82.hex_52.Def_OAI_Combinatorics_MatchingPSD_PartialColorings__MatchingAffineLift
import Definitions.hex_05.hex_6d.Def_OAI_Combinatorics_MatchingPSD_TableCoordinates__MatchingAffineLift
import Definitions.hex_a2.hex_05.Def_OAI_Combinatorics_MatchingPSD_TablePolynomials__MatchingAffineLift
import Definitions.hex_e9.hex_62.Def_OAI_Combinatorics_MatchingPSD_PermutationSmoothing__MatchingAffineLift
import Definitions.hex_88.hex_f6.Def_OAI_Combinatorics_MatchingPSD_MatchingFibers__MatchingAffineLift
import Definitions.hex_59.hex_75.Def_OAI_Combinatorics_MatchingPSD_GlobalGeometry__MatchingAffineLift
import Definitions.hex_a1.hex_cb.Def_OAI_Combinatorics_MatchingPSD_AdmissibleTables__MatchingAffineLift
import Definitions.hex_20.hex_eb.Def_OAI_Combinatorics_MatchingPSD_CutGeometry__MatchingAffineLift
import Definitions.hex_8a.hex_d4.Def_OAI_Combinatorics_MatchingPSD_CellAverages__MatchingAffineLift

namespace OAI

universe u_1 u_2

namespace PerfectMatchingPSD
open Matrix
open scoped MatrixOrder Matrix.Norms.Frobenius
variable {R : Type u_1} [Fintype R] [DecidableEq R]

def sequentialProduct : {q : ℕ} → (Fin q → Bool → Matrix R R ℝ) →
    (Fin q → Bool) → Matrix R R ℝ
  | 0, _, _ => 1
  | _+1, F, y => F 0 (y 0) * sequentialProduct (Fin.tail F) (Fin.tail y)

end PerfectMatchingPSD

end OAI


