-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.locHeight_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:16:53.38406+00:00
-- url     : https://prove2.me/submissions/b93e6185-ad3b-441d-837d-875847ccd2a3

import Mathlib
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
variable {E : Type*} [NormedField E] {n : ℕ}
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution {g : GL (Fin n) E} {c : ℝ} (hc : 1 ≤ c)
    (h₁ : ∀ i j, ‖(g : Matrix (Fin n) (Fin n) E) i j‖ ≤ c)
    (h₂ : ∀ i j, ‖((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) i j‖ ≤ c) :
    locHeight g ≤ c := by
  refine max_le hc ?_
  have hc0 : 0 ≤ c := le_trans zero_le_one hc
  have : (Finset.univ.sup fun p : Fin n × Fin n =>
      max ‖(g : Matrix (Fin n) (Fin n) E) p.1 p.2‖₊
        ‖((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) p.1 p.2‖₊) ≤ ⟨c, hc0⟩ :=
    Finset.sup_le fun p _ => max_le (h₁ p.1 p.2) (h₂ p.1 p.2)
  exact this
end GroundTheory.Automorphic.AutomorphicForm
