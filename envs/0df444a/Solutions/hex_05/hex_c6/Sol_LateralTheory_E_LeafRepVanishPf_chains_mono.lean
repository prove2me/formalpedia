-- Prove2me | solution 1 for LateralTheory.E.LeafRepVanishPf.chains_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:59:47.856204+00:00
-- url     : https://prove2.me/submissions/3d225d7a-4534-4275-a8a8-23677fb2de3a

import Definitions.hex_88.hex_75.Def_Development_EtaleCohomology_EtaleSheaves_LeafSupport
import Definitions.hex_51.hex_02.Def_Development_EtaleCohomology_EtaleSheaves_LeafRepVanishPf
import Theorems.hex_de.hex_c8.Thm_LateralTheory_E_LeafRepVanishPf_free_mono
import Theorems.hex_97.hex_57.Thm_LateralTheory_E_LeafRepVanishPf_chains_f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafRepVanishPf
variable (R : Type) [CommRing R]
namespace LateralTheory.E.LeafRepVanishPf
theorem _root_.solution {U E : Spc} (f : U ⟶ E) [Mono f] (p : ℤ) : Mono (((chains R).map f).f p) := by
  by_cases hp : p ≤ 0
  · obtain ⟨N, rfl⟩ : ∃ N : ℕ, p = -(N : ℤ) := ⟨p.natAbs, by omega⟩
    rw [chains_f]
    have := free_mono R (f.app (op (SimplexCategory.mk N)))
    infer_instance
  · have hz : IsZero (((chains R).obj U).X p) :=
      HomologicalComplex.isZero_extend_X _ _ _ (fun i hi => by
        change -(i : ℤ) = p at hi; omega)
    exact ⟨fun a b _ => hz.eq_of_tgt a b⟩
end LateralTheory.E.LeafRepVanishPf
