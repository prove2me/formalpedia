-- Prove2me | Definitions.hex_a8.hex_79.Def_Ocampo_Surfaces
-- name    : Ocampo_Surfaces
-- status  : Definition
-- author  : @LG
-- created : 2026-12-06T09:42:29.328584+00:00
-- url     : https://prove2.me/theorems/a879e583-a1f7-5ec0-984a-232a5e1f5924
-- title:
--   The surfaces $S^2$ and $D^2$ with their base points
-- statement:
--   The two surfaces on which the braid groups of the thesis are built, with their standard base points.
--
--   1. `Sphere2` is the unit $2$-sphere $S^2 \subseteq \mathbb{R}^3$, realized as the subtype of $\mathbb{R}^3$ (the type `EuclideanSpace ℝ (Fin 3)`) cut out by `Metric.sphere 0 1`.
--   2. `sphere2Base` is the point $(1, 0, 0) \in S^2$; it is the base point of the homotopy groups of $S^2$ appearing in the theorems.
--   3. `Disk2` is the closed unit disk $D^2 \subseteq \mathbb{R}^2$, realized as the subtype cut out by `Metric.closedBall 0 1`.
--   4. `disk2Centre` is the centre $0 \in D^2$, a convenient auxiliary point.
--
--   Both base points carry proofs of membership in their surface. No mathematical content is proved: the file only fixes the ambient surfaces and their base points.
--
--   **Formalization Note.** The four declarations are `abbrev`s; the two base points are marked `noncomputable` because they are built over the real numbers.
-- source:
--   Oscar Eduardo Ocampo Uribe, "Grupos de tranças Brunnianas e grupos de homotopia da esfera S²", PhD thesis, Universidade de São Paulo, 2013, https://scholar.archive.org/work/nil2gnhwfjgflnhznhmtfgjbsa/access/wayback/http://www.teses.usp.br/teses/disponiveis/45/45131/tde-27092013-115220/publico/Oscar_Ocampo_Tese_Doutorado.pdf — Chapter 1: the surfaces on which the braid groups are taken ($S^2$, §3; $D^2$, §2).

import Mathlib

/-!
# Ocampo — the surfaces `S²` and `D²`

Concrete models of the two surfaces used in the formalization of Ocampo's thesis
"Brunnian braid groups and homotopy groups of the 2-sphere" (USP, 2013): the unit
$2$-sphere $S^2 \subseteq \mathbb{R}^3$ and the closed unit disk
$D^2 \subseteq \mathbb{R}^2$, each with its standard base point.
-/

namespace Ocampo

/-- The unit $2$-sphere $S^2 \subseteq \mathbb{R}^3$. -/
abbrev Sphere2 : Type := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The point $(1, 0, 0) \in S^2$, used as the base point of the homotopy groups of $S^2$. -/
noncomputable abbrev sphere2Base : Sphere2 :=
  ⟨EuclideanSpace.single (0 : Fin 3) 1, by simp⟩

/-- The closed unit disk $D^2 \subseteq \mathbb{R}^2$. -/
abbrev Disk2 : Type := ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)

/-- The centre of the disk, used as a convenient point of $D^2$. -/
noncomputable abbrev disk2Centre : Disk2 := ⟨0, by simp⟩

end Ocampo


