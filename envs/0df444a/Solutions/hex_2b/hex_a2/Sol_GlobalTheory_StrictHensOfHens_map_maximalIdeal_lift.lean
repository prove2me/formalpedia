-- Prove2me | solution 1 for GlobalTheory.StrictHensOfHens.map_maximalIdeal_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:08:33.121381+00:00
-- url     : https://prove2.me/submissions/a217957f-4485-4fd2-8ca2-1f04d3e73704

import Mathlib
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteAlgebrasOverHenselianAndComplete
import Definitions.hex_e5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveBaseChangeResidueFieldOfFiniteEtale
import Definitions.hex_84.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOneTmulOfSurjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.StrictHensOfHens
open Polynomial
variable {R : Type} [CommRing R] [HenselianLocalRing R] {Ω : Type} [Field Ω]
  [Algebra (ResidueField R) Ω] [IsSepClosure (ResidueField R) Ω]
namespace GlobalTheory.StrictHensOfHens
theorem _root_.solution (E : Idx R Ω) :
    (maximalIdeal R).map (algebraMap R (Lift R Ω E)) = maximalIdeal (Lift R Ω E) :=
  Algebra.FormallyUnramified.map_maximalIdeal
end GlobalTheory.StrictHensOfHens
