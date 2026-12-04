-- Prove2me | solution 1 for CompanionTheory.Mirab.Restr.isCuspidal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:55:23.533498+00:00
-- url     : https://prove2.me/submissions/2ea5a033-7d3a-484c-82fa-4c459f026ea1

import Mathlib
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_58.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalWhittaker
import Definitions.hex_3e.hex_32.Def_Development_AutomorphicSpectrum_Proofs_SemilocalMultiplicity_GelfandGraevMultOneHolds
import Definitions.hex_46.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspace
import Definitions.hex_4c.hex_32.Def_CompanionTheory_AutomorphicTheory_MirabolicRestriction_MirabolicInduction_IndFacts
import Definitions.hex_87.hex_3b.Def_CompanionTheory_AutomorphicTheory_MirabolicRestriction_MirabolicInduction_CuspidalRestrictsToInduced
import Theorems.hex_01.hex_c6.Thm_CompanionTheory_Mirab_Restr_fixed_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open CompanionTheory CompanionTheory.Mirab CompanionTheory.Mirab.Restr
variable {k : Type} [Field k] [Fintype k] [DecidableEq k] {N : ℕ}
namespace CompanionTheory.Mirab.Restr
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (GL (Fin N) k) V) (h : GlobalTheory.FiniteGL.IsCuspidal ρ) :
    Formalism.IrreducibleCountingLemmas.TYPES.IsCuspidal k (FDRep.of ρ) :=
  fun s b hb hs v hv => fixed_eq_zero ρ h s b hb hs v hv
end CompanionTheory.Mirab.Restr
