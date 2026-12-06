-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.NonPrime.propSupp_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T20:47:37.92795+00:00
-- url     : https://prove2.me/submissions/a6c3db4b-f974-4273-bf31-84a4e3539b43

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_78.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSectionsStatement
import Definitions.hex_76.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSectionsStatement
import Definitions.hex_e3.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoherentSubobjectCoherentStatement
import Definitions.hex_12.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictedSystemKilledByIdealStatement
import Definitions.hex_c5.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesClosedSystemStatement
import Definitions.hex_d3.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalExistenceProductIdeal
import Theorems.hex_48.hex_16.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_of_epi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.NonPrime
variable {X : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.GE.NonPrime
theorem _root_.solution {A : Type} [CommRing A] [X.Over (Spec (.of A))] {E : X.Modules}
    {S S' : Subobject E} (h : S ≤ S') (hS : PropSupp A S) : PropSupp A S' := by
  obtain ⟨T, hT, hsupp⟩ := hS
  refine ⟨T, hT, ?_⟩
  have w : S.arrow ≫ cokernel.π S'.arrow = 0 := by
    rw [← Subobject.ofLE_arrow h, Category.assoc, cokernel.condition, comp_zero]
  have : Epi (cokernel.desc S.arrow (cokernel.π S'.arrow) w) :=
    epi_of_epi_fac (cokernel.π_desc S.arrow (cokernel.π S'.arrow) w)
  exact Scheme.Modules.SupportedIn.of_epi (cokernel.desc S.arrow (cokernel.π S'.arrow) w) hsupp
end GlobalTheory.CompanionTheory.GE.NonPrime
