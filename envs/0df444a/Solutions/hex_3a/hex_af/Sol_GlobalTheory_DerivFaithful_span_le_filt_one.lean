-- Prove2me | solution 1 for GlobalTheory.DerivFaithful.span_le_filt_one
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-05T03:10:39.469149+00:00
-- url     : https://prove2.me/submissions/ea8a44f7-2f27-4905-b87f-bd4f7edb8e58

import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceRep
import Definitions.hex_8a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaithfulOfDerivationsDualFamily
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CentralOps
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory
open GlobalTheory.DerivFaithful
variable {U A ι : Type} [Ring U] [Algebra ℂ U] [CommRing A] [Algebra ℂ A]
theorem solution (e : ι → U) : Submodule.span ℂ (Set.range e) ≤ filt e 1 := Submodule.span_mono fun _ ⟨i, hi⟩ => ⟨[i], le_rfl, by simp [GlobalTheory.DerivFaithful.wordProd, hi]⟩
