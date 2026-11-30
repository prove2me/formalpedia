-- Prove2me | Definitions.hex_73.hex_50.Def_OAI_Combinatorics_MatchingPSD_Padding
-- name    : OAI_Combinatorics_MatchingPSD_Padding
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-18T04:24:24.142979+00:00
-- url     : https://prove2.me/theorems/73501215-912f-406e-bc57-4f82e1f473bb
-- title:
--   Odd cuts from two-colourings with an odd number of marked vertices
-- statement:
--   This file turns a two-colouring of a finite set, identified with $\{0,\dots,n-1\}$, into an odd-cut row of the perfect-matching slack matrix.
--
--   **Odd cuts.** An *odd cut* of $\{0,\dots,n-1\}$ is a subset $U\subseteq\{0,\dots,n-1\}$ with $|U|$ odd. In the slack matrix of the perfect matching problem, the row of $U$ evaluated at a perfect matching is the number of matching edges with exactly one endpoint in $U$, minus one.
--
--   **Colour cut.** Let $V$ be a finite set, $e:V\to\{0,\dots,n-1\}$ a bijection and $z:V\to\{\mathrm{false},\mathrm{true}\}$ a colouring such that $|\{v\in V: z(v)=\mathrm{true}\}|$ is odd. The colour cut is
--   $$
--   U(e,z)=\{u\in\{0,\dots,n-1\}:\ z(e^{-1}(u))=\mathrm{true}\}=e\bigl(z^{-1}(\mathrm{true})\bigr),
--   $$
--   an odd cut, since $e$ preserves cardinalities.
--
--   In the lower-bound argument $V$ is the global vertex set of the construction together with extra padding vertices (coloured false and matched among themselves), $z$ is one of its cut colourings, and $e$ identifies $V$ with the vertex set of $K_n$. The slack of the row $U(e,z)$ at the perfect matching obtained from a pairing $M$ of $V$ by transport along $e$ is the number of true-coloured vertices whose partner is false-coloured, minus one; this is how the abstract cut colourings become genuine rows of the slack matrix.
--
--   **Formalization Note** The Lean name is `colorCut e z hz`, where `hz` is the oddness hypothesis; `OddCut n` is the subtype of `Finset (Fin n)` of odd cardinality, and the oddness of the image is obtained by transporting cardinalities along `e`. The slack formula of the last paragraph is a separate lemma.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/MatchingPSD/Padding.lean

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/MatchingPSD/Padding.lean by skeleton subtraction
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
import Definitions.hex_22.hex_6b.Def_OAI_Combinatorics_MatchingPSD_CutGeometry
import Definitions.hex_50.hex_4a.Def_OAI_Combinatorics_MatchingPSD_CellAverages
import Definitions.hex_92.hex_ca.Def_OAI_Combinatorics_MatchingPSD_SequentialTests
import Definitions.hex_4c.hex_13.Def_OAI_Combinatorics_MatchingPSD_MatrixAverages
import Definitions.hex_77.hex_a8.Def_OAI_Combinatorics_MatchingPSD_PolynomialInterpolation
import Definitions.hex_38.hex_b4.Def_OAI_Combinatorics_MatchingPSD_MatrixInterpolation
import Definitions.hex_ee.hex_cf.Def_OAI_Combinatorics_MatchingPSD_GoodCells
import Definitions.hex_91.hex_93.Def_OAI_Combinatorics_MatchingPSD_CellDecoder
import Definitions.hex_6f.hex_35.Def_OAI_Combinatorics_MatchingPSD_MatchingConversion

namespace OAI

universe u_1 u_2 u_3 u_4 u_5 u_6 u_7

namespace PerfectMatchingPSD
open MatchingSmoothing Matrix
open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable def colorCut {n : ℕ} {V : Type u_1} [Fintype V]
    (e : V ≃ Fin n) (z : V → Bool) (hz : Odd (Fintype.card {v // z v = true})) : OddCut n := by
  classical
  refine ⟨Finset.univ.filter (fun v => z (e.symm v) = true), ?_⟩
  have he := Fintype.card_congr (Equiv.subtypeEquivOfSubtype' (p := fun v => z v = true) e)
  have ho : Odd (Fintype.card {v : Fin n // z (e.symm v) = true}) := by
    rw [← he]
    exact hz
  simpa only [Fintype.card_subtype] using ho

end PerfectMatchingPSD

end OAI


