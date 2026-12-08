-- Prove2me | solution 1 for GlobalTheory.FinPl.GlobImage.infPart_pure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:29:15.323648+00:00
-- url     : https://prove2.me/submissions/6daa53b0-ab52-4402-b9ab-9ba36bb66608

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_03.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SelfDualLatticeImageAdelicUnitary
import Definitions.hex_e5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeCompletionAtPlacesMemCompletedHermitianLaStatement
import Definitions.hex_d7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemLatticeCompletionAtPlacesOfFinPartMemHatLattiStatement
import Definitions.hex_c7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFiniteComponentUnitaryActingOnFiniteSupporStatement
import Definitions.hex_d2.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualImageAdelicPointWittCore

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.GlobImage
variable {D : D7}
namespace GlobalTheory.FinPl.GlobImage
theorem _root_.solution (α : Af D.host.F) (e : D.host.E) :
    infPart D ((pairA D.host.F 0 α) ⊗ₜ[D.host.F] e) = 0 := by
  unfold infPart
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.map_tmul]
  have : fstA D.host.F (pairA D.host.F 0 α) = 0 := rfl
  rw [this, TensorProduct.zero_tmul]
end GlobalTheory.FinPl.GlobImage
