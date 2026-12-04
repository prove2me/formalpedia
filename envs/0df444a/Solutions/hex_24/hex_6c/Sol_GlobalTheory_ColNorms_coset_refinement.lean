-- Prove2me | solution 1 for GlobalTheory.ColNorms.coset_refinement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:02:38.555765+00:00
-- url     : https://prove2.me/submissions/afcc5cc0-e7e9-4685-aebf-596b5d3f3b73

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_d5.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TopPlaceLogTheta
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_a0.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetIndicatorThetaRefinementProof
import Theorems.hex_d8.hex_25.Thm_Formalism_L2_Ker_indAdd_of
import Theorems.hex_1f.hex_6a.Thm_Formalism_L2_Ker_indTieD_of_la
import Theorems.hex_53.hex_24.Thm_Formalism_L2_Ker_lattice_classes_finite_refinement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ColNorms
open NumberField IsDedekindDomain Formalism.L2.Ker
namespace GlobalTheory.ColNorms
theorem _root_.solution : CosetRefinement := by
  intro X A a b S Md _ _ hOdd hLa
  exact indAdd_of A a b S Md hOdd.pos (lattice_classes_finite_refinement X a b S) (indTieD_of_la A a b S Md hOdd.pos hLa)
end GlobalTheory.ColNorms
