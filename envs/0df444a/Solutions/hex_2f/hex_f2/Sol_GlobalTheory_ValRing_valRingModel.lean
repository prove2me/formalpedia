-- Prove2me | solution 1 for GlobalTheory.ValRing.valRingModel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:38:08.715561+00:00
-- url     : https://prove2.me/submissions/1f5692df-7bba-4a6c-98ff-29118b2cdacf

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_1b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgClosedResidueField
import Definitions.hex_47.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ClosedBallValuationSubringToSubring
import Definitions.hex_d2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationRingModel
import Theorems.hex_b6.hex_e8.Thm_GlobalTheory_ValRing_conj
import Theorems.hex_24.hex_88.Thm_GlobalTheory_ValRing_exists_cover
import Theorems.hex_61.hex_e9.Thm_GlobalTheory_ValRing_res_algClosed
import Theorems.hex_5b.hex_42.Thm_GlobalTheory_ValRing_mem_maximalIdeal_unitBall
import Theorems.hex_ac.hex_bf.Thm_GlobalTheory_ValRing_isOpen_unitBall
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.ValRing
namespace GlobalTheory.ValRing
theorem _root_.solution : ValRingModel := by
  intro l _
  let O : ValuationSubring (Qbar l) := unitBall
  refine ⟨O, inferInstance, inferInstance, res_algClosed O, algebraMap O (Qbar l), fun a b h => Subtype.ext h,
    ?_, fun x => mem_maximalIdeal_unitBall x, ?_⟩
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  · intro Γ _ _ _ _ n ρ hρ
    obtain ⟨S, h1, hS⟩ := exists_cover O isOpen_unitBall ρ hρ
    exact conj O ρ S hS h1
end GlobalTheory.ValRing
