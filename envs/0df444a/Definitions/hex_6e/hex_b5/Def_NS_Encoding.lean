-- Prove2me | Definitions.hex_6e.hex_b5.Def_NS_Encoding
-- name    : NS_Encoding
-- status  : Definition
-- author  : @LG
-- created : 2026-12-11T01:04:39.684905+00:00
-- url     : https://prove2.me/theorems/6eb5aec8-cffd-50e2-a645-276706f42033
-- title:
--   Nielsen–Semita: Encoding
-- statement:
--   Topological encodings of a Levin cover: a space with nested open stages reflecting the cover stages, and a compact set containing the encoded image. $\mathrm{CoversClosure}$ says the open stages cover the compact set; $\mathrm{NoBoundaryEscape}$ says every non-image point of the compact set lies in some open stage. $S^3$ is the unit sphere in $\mathbb{R}^4$.
-- source:
--   https://github.com/startigerjln/P-vs-NP-where-P-NP---Nielsen-with-work-from-Semita/blob/33798d46bd75d122a22790d7064f261ae3044382/NielsenSemita_P_eq_NP.lean#L332-L435

import Mathlib
import Definitions.hex_06.hex_b7.Def_NS_LevinCover

namespace NielsenSemitaLogic
structure SATEncoding {X : Type} (L : LevinCover X) where
  Space : Type
  top : TopologicalSpace Space
  encode : X → Space
  openStage : ℕ → Set Space
  openStage_isOpen : ∀ k : ℕ, @IsOpen Space top (openStage k)
  openStage_nested : ∀ k : ℕ, openStage k ⊆ openStage (k + 1)
  encode_respects : ∀ (k : ℕ) (φ : X), φ ∈ L.stage k ↔ encode φ ∈ openStage k

structure CompactClosure {X : Type} {L : LevinCover X} (E : SATEncoding L) where
  F : Set E.Space
  isCompact : @IsCompact E.Space E.top F
  contains_image : ∀ φ : X, E.encode φ ∈ F

def CoversClosure {X : Type} {L : LevinCover X}
    (E : SATEncoding L) (C : CompactClosure E) : Prop :=
  C.F ⊆ ⋃ k : ℕ, E.openStage k

def NoBoundaryEscape {X : Type} {L : LevinCover X}
    (E : SATEncoding L) (C : CompactClosure E) : Prop :=
  ∀ x ∈ C.F, (∀ φ : X, E.encode φ ≠ x) → ∃ k : ℕ, x ∈ E.openStage k

noncomputable abbrev S3 : Set (EuclideanSpace ℝ (Fin 4)) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

end NielsenSemitaLogic


