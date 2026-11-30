-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PresRho.upper_e_mem_Jp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:39:59.16354+00:00
-- url     : https://prove2.me/submissions/2fd69592-62ba-4b8c-a688-9c3db67ef938

import Mathlib
import Definitions.hex_59.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqZeroOfMem
import Definitions.hex_03.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBPEqWigMapsValueECas
import Definitions.hex_f0.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirEqOfSingularWeightVector
import Theorems.hex_42.hex_af.Thm_GlobalTheory_CompanionTheory_PresRho_vermaIdeal_le_Jp
import Theorems.hex_e4.hex_cd.Thm_GroundTheory_Automorphic_HarishChandra_nPlusU_le_vermaIdeal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory.Automorphic.HarishChandra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresRho
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.PresRho
theorem _root_.solution (a : Fin n × Fin n) (ha : IsUpper a) : e a ∈ Jp n :=
  vermaIdeal_le_Jp (nPlusU_le_vermaIdeal _ (Submodule.subset_span ⟨1, a, ha, one_mul _⟩))
end GlobalTheory.CompanionTheory.PresRho
