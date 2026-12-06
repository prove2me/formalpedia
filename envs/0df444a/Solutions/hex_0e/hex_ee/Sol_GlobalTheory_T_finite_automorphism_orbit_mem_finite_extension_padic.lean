-- Prove2me | solution 1 for GlobalTheory.T.finite_automorphism_orbit_mem_finite_extension_padic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:56:06.568774+00:00
-- url     : https://prove2.me/submissions/6da5702b-42a2-4f40-9491-eca6c54f7294

import Mathlib
import Definitions.hex_1c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteAutomorphismOrbitMemFiniteExtensionPadic
import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_47.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteAutomorphismOrbitMemFiniteExtensionPadicStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_26.hex_5f.Thm_GlobalTheory_orbit_finite_mem_finite_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.DefU Formalism.BasicNotions Formalism.ConjugateSelfDual GlobalTheory.Cong
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (J : Type) (z : J → ℂ), (Set.range fun σ : ℂ ≃+* ℂ => fun j => σ (z j)).Finite → ∃ L : IntermediateField ℚ_[l] (Qbar l), FiniteDimensional ℚ_[l] L ∧ ∀ j, ι.symm (z j) ∈ L := by
  first | exact @GlobalTheory.orbit_finite_mem_finite_ext | exact GlobalTheory.orbit_finite_mem_finite_ext | (intros; apply GlobalTheory.orbit_finite_mem_finite_ext; all_goals assumption)
end _root_.GlobalTheory.T
