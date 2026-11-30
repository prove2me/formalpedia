-- Prove2me | solution 1 for GlobalTheory.StrictHensOfHens.ofA_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:17:52.450523+00:00
-- url     : https://prove2.me/submissions/0d8f2cbb-23c7-4784-9bed-2b3b9ccbc536

import Mathlib
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteAlgebrasOverHenselianAndComplete
import Definitions.hex_e5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveBaseChangeResidueFieldOfFiniteEtale
import Definitions.hex_84.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOneTmulOfSurjective
import Theorems.hex_35.hex_c0.Thm_GlobalTheory_StrictHensOfHens_trans_injective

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
theorem _root_.solution (E : Idx R Ω) : Function.Injective (ofA R Ω E) :=
  DirectLimit.mk_injective (trans R Ω) (fun i j h => trans_injective i j h) E
end GlobalTheory.StrictHensOfHens
