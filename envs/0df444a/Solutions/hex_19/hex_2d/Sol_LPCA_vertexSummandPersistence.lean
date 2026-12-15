-- Prove2me | solution 1 for LPCA.vertexSummandPersistence
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-15T00:58:23.250118+00:00
-- url     : https://prove2.me/submissions/5c7989c0-aea0-40ed-a6cd-715b993015a1

import Definitions.hex_b4.hex_45.Def_LPCA_Solutions_LPCA_VertexPiecePersistence_MinusOne20261025_Defs
import Definitions.hex_c2.hex_65.Def_LPCA_Solutions_LPCA_VertexSupportPieces_SixTwo20261211_Defs
import Definitions.hex_45.hex_48.Def_LPCA_Solutions_LPCA_VertexDegreeIndices_MinusOne20261025_Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open LPCA

open CategoryTheory

namespace LPCA.VertexSummandPub

open CategoryTheory CategoryTheory.Limits

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

/-- Glue: `zeroDegreeVertexPersistenceIso` with the complementary degree named `b`. -/
theorem zero_iso (rank : V ↪ ℕ) (K : Complex V) (f : Finset V → ℝ)
    (hf : FiltrationMonotone K f) (i : V) (a : V → ℤ) (b : {v : V // v ≠ i} → ℤ) (q : ℕ)
    (ha : a i = 0) (hab : a ∘ complementEmbedding i = b) :
    Nonempty (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i) a q ≅
      vertexDeletionPiecePersistence k rank K f hf i b q) := by
  subst hab
  exact ⟨zeroDegreeVertexPersistenceIso k rank K f hf i a q ha⟩

/-- Glue: `positiveDegreeVertexPersistenceIso` with the complementary degree named `b`. -/
theorem pos_iso (rank : V ↪ ℕ) (K : Complex V) (f : Finset V → ℝ)
    (hf : FiltrationMonotone K f) (i : V) (a : V → ℤ) (b : {v : V // v ≠ i} → ℤ) (q : ℕ)
    (ha : 0 < a i) (hab : a ∘ complementEmbedding i = b) :
    Nonempty (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i) a q ≅
      vertexLinkPiecePersistence k rank K f hf i b q) := by
  subst hab
  exact ⟨positiveDegreeVertexPersistenceIso k rank K f hf i a q ha⟩

end LPCA.VertexSummandPub

namespace LPCA

open CategoryTheory CategoryTheory.Limits

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

/-- Copied verbatim from the certified `Solutions/LPCA_VertexPiecePersistence.lean`. -/
theorem negativeDegreeVertexPersistence_isZero (rank : V ↪ ℕ)
    (K : Complex V) (f : Finset V → ℝ) (hf : FiltrationMonotone K f)
    (i : V) (a : V → ℤ) (q : ℕ) (ha : a i < 0) :
    IsZero (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i) a q) :=
  Functor.isZero _ (fun t =>
    negativeDegreeVertexSupportPiece_isZero k rank (level K f hf (OrderDual.ofDual t)) i a q ha)

end LPCA

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

theorem solution (rank : V ↪ ℕ)
    (K : Complex V) (f : Finset V → ℝ) (hf : FiltrationMonotone K f)
    (i : V) (q : ℕ) (c : ℤ) (b : {v : V // v ≠ i} → ℤ) :
    (c = 0 →
      Nonempty (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c b) q ≅
        vertexDeletionPiecePersistence k rank K f hf i b q)) ∧
    (1 ≤ c →
      Nonempty (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c b) q ≅
        vertexLinkPiecePersistence k rank K f hf i b q)) ∧
    (c ≤ -1 →
      Limits.IsZero (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
        (extendVertexDegree i c b) q)) ∧
    (∀ c' : ℤ, 1 ≤ c → 1 ≤ c' →
      Nonempty (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c b) q ≅
        supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c' b) q)) := by
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, fun c' hc hc' => ?_⟩
  · exact LPCA.VertexSummandPub.zero_iso k rank K f hf i (extendVertexDegree i c b) b q
      ((extendVertexDegree_self i c b).trans hc) (extendVertexDegree_complement i c b)
  · exact LPCA.VertexSummandPub.pos_iso k rank K f hf i (extendVertexDegree i c b) b q
      (by rw [extendVertexDegree_self]; omega) (extendVertexDegree_complement i c b)
  · exact LPCA.negativeDegreeVertexPersistence_isZero k rank K f hf i (extendVertexDegree i c b) q
      (by rw [extendVertexDegree_self]; omega)
  · obtain ⟨e₁⟩ := LPCA.VertexSummandPub.pos_iso k rank K f hf i (extendVertexDegree i c b) b q
      (by rw [extendVertexDegree_self]; omega) (extendVertexDegree_complement i c b)
    obtain ⟨e₂⟩ := LPCA.VertexSummandPub.pos_iso k rank K f hf i (extendVertexDegree i c' b) b q
      (by rw [extendVertexDegree_self]; omega) (extendVertexDegree_complement i c' b)
    exact ⟨e₁ ≪≫ e₂.symm⟩
