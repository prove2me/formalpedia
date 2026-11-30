-- Prove2me | Definitions.hex_22.hex_6b.Def_OAI_Combinatorics_MatchingPSD_CutGeometry
-- name    : OAI_Combinatorics_MatchingPSD_CutGeometry
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-18T04:00:21.589924+00:00
-- url     : https://prove2.me/theorems/226b69f5-8210-4b20-8254-f31e73701245
-- title:
--   The two-block, many-cell global vertex set and its cut colourings
-- statement:
--   This file fixes the global vertex set of the lower-bound construction and the two-colourings that describe its odd cuts.
--
--   1. **Global vertex set.** For $s,q\in\mathbb{N}$,
--   $$
--   \mathcal G_{s,q}=(A\sqcup B)\sqcup\bigl(\{0,\dots,q-1\}\times C\bigr),\qquad A=B=\{0,\dots,2s\},\quad C=\{0,\dots,s-1\}\times\{\mathrm{false},\mathrm{true}\}.
--   $$
--   It consists of two blocks $A$, $B$ of odd size $2s+1$ and $q$ cells $C_i=\{i\}\times C$ of even size $2s$, so it has $2s(q+2)+2$ vertices.
--   2. **Local cut colouring.** For a bit $b$, the map $\lambda_b:\{0,1,2\}\to\{\mathrm{false},\mathrm{true}\}$ is $\lambda_b(0)=\mathrm{true}$, $\lambda_b(1)=\mathrm{false}$, $\lambda_b(2)=b$.
--   3. **Global cut colouring.** For sets $A,B,C,I$ and $y:I\to\{\mathrm{false},\mathrm{true}\}$, the colouring $\gamma_y$ of $(A\sqcup B)\sqcup(I\times C)$ is $\mathrm{true}$ on $A$, $\mathrm{false}$ on $B$, and $y(i)$ on the cell $\{i\}\times C$.
--
--   Composed with the block colouring of a three-block set ($A\mapsto0$, $B\mapsto1$, third block $\mapsto2$), $\lambda_b$ selects the side $A$ (for $b=\mathrm{false}$) or $A\cup C$ (for $b=\mathrm{true}$) of a local cut. On $\mathcal G_{s,q}$, the true side of $\gamma_y$ is $U_y=A\cup\bigcup_{i:\,y(i)=\mathrm{true}}C_i$, which has odd size $2s+1+2s\cdot\#\{i: y(i)=\mathrm{true}\}$. So every bit string $y$ of length $q$ gives an odd cut, and for a perfect matching $M$ the number of true-coloured vertices whose partner is false-coloured is the number of edges of $M$ crossing $U_y$. These $2^q$ odd cuts are the rows of the slack matrix on which the lower-bound argument concentrates.
--
--   **Formalization Note** The Lean names are `GlobalVertices s q`, `localCutColor b` (the vector `![true,false,b]`) and `globalCutColor y`; colours are Lean `Bool`s. The parity and crossing-count facts in the last paragraph are proved in separate lemmas, not in this file.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/MatchingPSD/CutGeometry.lean

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/MatchingPSD/CutGeometry.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the MatchingPSD mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_48.hex_0c.Def_MatchingPSD
import Definitions.hex_52.hex_79.Def_OAI_Combinatorics_MatchingPSD_EdgeProducts
import Definitions.hex_f7.hex_d2.Def_OAI_Combinatorics_MatchingPSD_Pairings
import Definitions.hex_b7.hex_44.Def_OAI_Combinatorics_MatchingPSD_RepresentationDimension
import Definitions.hex_71.hex_99.Def_OAI_Combinatorics_MatchingPSD_ColoringCounts
import Definitions.hex_e0.hex_2f.Def_OAI_Combinatorics_MatchingPSD_TransitionMatrices
import Definitions.hex_75.hex_3e.Def_OAI_Combinatorics_MatchingPSD_TensorBounds
import Definitions.hex_32.hex_98.Def_OAI_Combinatorics_MatchingPSD_TypeProbabilities
import Definitions.hex_49.hex_0f.Def_OAI_Combinatorics_MatchingPSD_TableMoments
import Definitions.hex_b8.hex_9e.Def_OAI_Combinatorics_MatchingPSD_IncidenceKernels
import Definitions.hex_d5.hex_45.Def_OAI_Combinatorics_MatchingPSD_MatchingIncidence
import Definitions.hex_e0.hex_1a.Def_OAI_Combinatorics_MatchingPSD_SpectralContraction
import Definitions.hex_b5.hex_31.Def_OAI_Combinatorics_MatchingPSD_EquivariantCompression
import Definitions.hex_c8.hex_c2.Def_OAI_Combinatorics_MatchingPSD_PolynomialSpaces
import Definitions.hex_a2.hex_cb.Def_OAI_Combinatorics_MatchingPSD_FiberAverages
import Definitions.hex_29.hex_cb.Def_OAI_Combinatorics_MatchingPSD_ScalarSmoothing
import Definitions.hex_8c.hex_c8.Def_OAI_Combinatorics_MatchingPSD_EdgeMonomials
import Definitions.hex_7f.hex_9c.Def_OAI_Combinatorics_MatchingPSD_PartialColorings
import Definitions.hex_a5.hex_b0.Def_OAI_Combinatorics_MatchingPSD_TableCoordinates
import Definitions.hex_cd.hex_61.Def_OAI_Combinatorics_MatchingPSD_TablePolynomials
import Definitions.hex_98.hex_ea.Def_OAI_Combinatorics_MatchingPSD_PermutationSmoothing
import Definitions.hex_db.hex_17.Def_OAI_Combinatorics_MatchingPSD_MatchingFibers
import Definitions.hex_8d.hex_68.Def_OAI_Combinatorics_MatchingPSD_GlobalGeometry
import Definitions.hex_53.hex_ed.Def_OAI_Combinatorics_MatchingPSD_AdmissibleTables

namespace OAI

universe u_1 u_2 u_3 u_4 u_5 u_6 u_7 u_8 u_9 u_10 u_11 u_12 u_13 u_14 u_15

namespace MatchingSmoothing
open scoped BigOperators
attribute [local instance] Classical.propDecidable

abbrev GlobalVertices (s q : ℕ) :=
  (Fin (2*s+1) ⊕ Fin (2*s+1)) ⊕ (Fin q × (Fin s × Bool))

def localCutColor (b : Bool) : Fin 3 → Bool := ![true,false,b]
def globalCutColor {A : Type u_1} {B : Type u_2} {C : Type u_3} {I : Type u_4} (y : I → Bool) : (A ⊕ B) ⊕ (I × C) → Bool :=
  Sum.elim (Sum.elim (fun _ => true) (fun _ => false)) (fun v => y v.1)

end MatchingSmoothing

end OAI


