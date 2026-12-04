-- Prove2me | Definitions.hex_7f.hex_e5.Def_GroundTheory_AutomorphicForms_HarishChandraCentre
-- name    : GroundTheory_AutomorphicForms_HarishChandraCentre
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T15:54:58.558195+00:00
-- url     : https://prove2.me/theorems/7fe5d794-58f6-5162-aaf7-cf5aac344c9b
-- title:
--   Harish Chandra Centre
-- statement:
--   Definitions and structural lemmas for Harish Chandra Centre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraCentre.lean

import Mathlib
import Definitions.hex_0f.hex_cd.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_Projection
import Definitions.hex_5f.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_Injective
import Definitions.hex_c7.hex_b4.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_VermaCoordEqZeroOfMemNPlusU
import Definitions.hex_16.hex_6d.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_LeadingTerm
import Definitions.hex_26.hex_e6.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_Symmetric
import Definitions.hex_ec.hex_fa.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_Capelli
import Definitions.hex_3e.hex_a4.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_Consequences
import Theorems.hex_ba.hex_46.Thm_GroundTheory_Automorphic_HarishChandra_adjoin_eq_symmetricSubalgebra
import Theorems.hex_de.hex_d8.Thm_GroundTheory_Automorphic_HarishChandra_capelli_mem_center
import Theorems.hex_e3.hex_15.Thm_GroundTheory_Automorphic_HarishChandra_harishChandraHom_injective
import Theorems.hex_d2.hex_f4.Thm_GroundTheory_Automorphic_HarishChandra_harishChandraHom_isSymmetric
import Theorems.hex_6c.hex_e6.Thm_GroundTheory_Automorphic_HarishChandra_totalDegree_harishChandraHom_capelli_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Automorphic.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
open MvPolynomial
variable {n : ℕ}
noncomputable def capelliCenter (k : ℕ) : Subalgebra.center ℂ (U n) :=
  ⟨capelli (k + 1), capelli_mem_center _⟩
theorem adjoin_harishChandraHom_capelli :
    Algebra.adjoin ℂ (Set.range fun k : Fin n => harishChandraHom (capelliCenter (n := n) k)) =
      symmetricSubalgebra (Fin n) ℂ :=
  adjoin_eq_symmetricSubalgebra _ (fun _ => harishChandraHom_isSymmetric _)
    (fun k => totalDegree_harishChandraHom_capelli_sub k)
theorem range_harishChandraHom :
    (harishChandraHom (n := n)).range = symmetricSubalgebra (Fin n) ℂ := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    exact harishChandraHom_isSymmetric z
  · rw [← adjoin_harishChandraHom_capelli, Algebra.adjoin_le_iff]
    rintro _ ⟨k, rfl⟩
    exact ⟨_, rfl⟩
noncomputable def harishChandraEquiv :
    Subalgebra.center ℂ (U n) ≃ₐ[ℂ] symmetricSubalgebra (Fin n) ℂ :=
  (AlgEquiv.ofInjective harishChandraHom harishChandraHom_injective).trans
    (Subalgebra.equivOfEq _ _ range_harishChandraHom)
end GroundTheory.Automorphic.HarishChandra


