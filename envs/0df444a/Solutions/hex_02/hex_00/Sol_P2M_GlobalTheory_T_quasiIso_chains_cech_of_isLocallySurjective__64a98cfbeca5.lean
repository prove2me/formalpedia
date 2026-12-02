-- Prove2me | solution 1 for P2M_GlobalTheory_T_quasiIso_chains_cech_of_isLocallySurjective__64a98cfbeca5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T16:02:54.785653+00:00
-- url     : https://prove2.me/submissions/4edc8e30-a618-43f9-aebb-89bfd9dec22f

import Mathlib
import Definitions.hex_ae.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiIsoChainsCechOfIsLocallySurjective
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_24.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiIsoChainsCechOfIsLocallySurjectiveStatement
import Theorems.hex_38.hex_31.Thm_GlobalTheory_EtC_quasiIso_chains_cech_of_isLocallySurjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (P Q : PSh) (f : P ⟶ Q), Presheaf.IsLocallySurjective Scheme.etaleTopology.{0} f → QuasiIso ((chains R).map (show ((Arrow.mk f).cechNerve : Spc) ⟶ disc.obj Q from (Arrow.mk f).augmentedCechNerve.hom)) := by
  first | exact @GlobalTheory.EtC.quasiIso_chains_cech_of_isLocallySurjective | exact GlobalTheory.EtC.quasiIso_chains_cech_of_isLocallySurjective | (intros; apply GlobalTheory.EtC.quasiIso_chains_cech_of_isLocallySurjective <;> assumption)
end _root_.GlobalTheory.T
