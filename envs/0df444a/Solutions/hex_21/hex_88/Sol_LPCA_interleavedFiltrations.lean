-- Prove2me | solution 1 for LPCA.interleavedFiltrations
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-15T00:53:30.16769+00:00
-- url     : https://prove2.me/submissions/542ba2a5-f485-4eb7-9f8c-71db50ea0c2f

import Definitions.hex_71.hex_71.Def_LPCA_Solutions_LPCA_InterleavedFiltrations_Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

/-! Helpers copied verbatim from the certified `Solutions/LPCA_InterleavedFiltrations.lean`
(they are not in the published bundle). -/

namespace LPCA

universe u

variable {V : Type u} [DecidableEq V]

/-- Lemma 3.14 on the actual sublevel face families, with the finite
supremum distance and all real filtration levels. -/
theorem interleaved_filtrations (K : Complex V) (f g : Finset V → ℝ)
    (hf : FiltrationMonotone K f) (hg : FiltrationMonotone K g) (t : ℝ) :
    (level K f hf t).faces ⊆ (level K g hg (t + filtrationDiscrepancy K f g)).faces ∧
      (level K g hg (t + filtrationDiscrepancy K f g)).faces ⊆
        (level K f hf (t + 2 * filtrationDiscrepancy K f g)).faces := by
  constructor
  · exact level_shift_subset_of_abs_le K f g hf hg _
      (abs_face_difference_le_discrepancy K f g) t
  · have hb : ∀ F ∈ K.faces, |g F - f F| ≤ filtrationDiscrepancy K f g := by
      intro F hF
      simpa only [abs_sub_comm] using abs_face_difference_le_discrepancy K f g F hF
    simpa only [two_mul, add_assoc] using level_shift_subset_of_abs_le K g f hg hf _ hb
      (t + filtrationDiscrepancy K f g)

theorem interleaved_deletions (K : Complex V) (f g : Finset V → ℝ)
    (hf : FiltrationMonotone K f) (hg : FiltrationMonotone K g) (i : V) (t : ℝ) :
    (deletion (level K f hf t) i).faces ⊆
        (deletion (level K g hg (t + filtrationDiscrepancy K f g)) i).faces ∧
      (deletion (level K g hg (t + filtrationDiscrepancy K f g)) i).faces ⊆
        (deletion (level K f hf (t + 2 * filtrationDiscrepancy K f g)) i).faces :=
  ⟨deletion_faces_mono (interleaved_filtrations K f g hf hg t).1 i,
    deletion_faces_mono (interleaved_filtrations K f g hf hg t).2 i⟩

theorem interleaved_links (K : Complex V) (f g : Finset V → ℝ)
    (hf : FiltrationMonotone K f) (hg : FiltrationMonotone K g) (σ : Finset V) (t : ℝ) :
    (link (level K f hf t) σ).faces ⊆
        (link (level K g hg (t + filtrationDiscrepancy K f g)) σ).faces ∧
      (link (level K g hg (t + filtrationDiscrepancy K f g)) σ).faces ⊆
        (link (level K f hf (t + 2 * filtrationDiscrepancy K f g)) σ).faces :=
  ⟨link_faces_mono (interleaved_filtrations K f g hf hg t).1 σ,
    link_faces_mono (interleaved_filtrations K f g hf hg t).2 σ⟩

end LPCA

open LPCA

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]

theorem solution (K : Complex V)
    (f g : Finset V → ℝ) (hf : FiltrationMonotone K f) (hg : FiltrationMonotone K g)
    (i : V) (t : ℝ) :
    ((level K f hf t).faces ⊆ (level K g hg (t + filtrationDiscrepancy K f g)).faces ∧
      (level K g hg (t + filtrationDiscrepancy K f g)).faces ⊆
        (level K f hf (t + 2 * filtrationDiscrepancy K f g)).faces) ∧
    ((deletion (level K f hf t) i).faces ⊆
        (deletion (level K g hg (t + filtrationDiscrepancy K f g)) i).faces ∧
      (deletion (level K g hg (t + filtrationDiscrepancy K f g)) i).faces ⊆
        (deletion (level K f hf (t + 2 * filtrationDiscrepancy K f g)) i).faces) ∧
    ((link (level K f hf t) {i}).faces ⊆
        (link (level K g hg (t + filtrationDiscrepancy K f g)) {i}).faces ∧
      (link (level K g hg (t + filtrationDiscrepancy K f g)) {i}).faces ⊆
        (link (level K f hf (t + 2 * filtrationDiscrepancy K f g)) {i}).faces) :=
  ⟨LPCA.interleaved_filtrations K f g hf hg t,
    LPCA.interleaved_deletions K f g hf hg i t,
    LPCA.interleaved_links K f g hf hg {i} t⟩
