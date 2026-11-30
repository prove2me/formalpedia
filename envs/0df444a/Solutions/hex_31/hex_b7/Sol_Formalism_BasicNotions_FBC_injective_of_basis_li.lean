-- Prove2me | solution 1 for Formalism.BasicNotions.FBC.injective_of_basis_li
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:46:26.843965+00:00
-- url     : https://prove2.me/submissions/80d4ec1b-b2e2-4fe4-81ae-19f15134c7e8

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.FBC
open TensorProduct IsLocalRing
namespace Formalism.BasicNotions.FBC
theorem _root_.solution {F X Y ι : Type*} [Field F] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    (f : X →ₗ[F] Y) (b : Basis ι F X) (h : LinearIndependent F (f ∘ b)) : Function.Injective f := by
  have hf : ∀ x, f x = Finsupp.linearCombination F (f ∘ b) (b.repr x) := by
    intro x
    conv_lhs => rw [← b.linearCombination_repr x]
    rw [Finsupp.apply_linearCombination]
  intro x y hxy
  rw [hf, hf] at hxy
  exact b.repr.injective (h hxy)
end Formalism.BasicNotions.FBC
