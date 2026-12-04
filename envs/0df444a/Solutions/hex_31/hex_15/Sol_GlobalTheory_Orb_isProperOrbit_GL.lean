-- Prove2me | solution 1 for GlobalTheory.Orb.isProperOrbit_GL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:35:38.576496+00:00
-- url     : https://prove2.me/submissions/d17be6ae-5f2a-4334-a51b-da1adcb0974e

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_33.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SecondCountableAndT2LocalField
import Definitions.hex_68.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeftMulMatrixTransfer
import Definitions.hex_c7.hex_06.Def_Formalism_RealPlaceAnalysis_InstMeasurableSpaceUJ
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Theorems.hex_69.hex_fe.Thm_GlobalTheory_Orb_isClosed_class_GL
import Theorems.hex_d6.hex_d6.Thm_GlobalTheory_ClassParam_exists_cyclic
import Theorems.hex_af.hex_3d.Thm_GlobalTheory_Orb_isProperOrbit_of_isClosed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Matrix Polynomial GlobalTheory.AdelicU NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.ClassParam (krylov exists_cyclic)
open Formalism.UG (cT IsHerm cT_mul cT_one)
open scoped TensorProduct Topology
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {A n : Type} [CommRing A] [IsArtinianRing A] [Fintype n] [DecidableEq n]
variable [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
namespace GlobalTheory.Orb
theorem _root_.solution [LocallyCompactSpace A] [SecondCountableTopology A] {g : GL n A} (hg : IsRegSS g.1) :
    IsProperOrbit (cent g) g := by
  have : LocallyCompactSpace (Matrix n n A) := inferInstanceAs (LocallyCompactSpace (n → n → A))
  have : SecondCountableTopology (Matrix n n A) := inferInstanceAs (SecondCountableTopology (n → n → A))
  have : LocallyCompactSpace (Matrix n n A)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology (Matrix n n A)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace (GL n A) := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  have : SecondCountableTopology (GL n A) := Units.isEmbedding_embedProduct.secondCountableTopology
  exact isProperOrbit_of_isClosed (isClosed_class_GL hg)
end GlobalTheory.Orb
