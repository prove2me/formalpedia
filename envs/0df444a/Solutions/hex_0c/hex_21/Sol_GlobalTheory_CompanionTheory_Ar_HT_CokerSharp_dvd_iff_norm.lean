-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.CokerSharp.dvd_iff_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:36:40.020133+00:00
-- url     : https://prove2.me/submissions/954bda9d-4985-49f0-91f7-4c33289b2062

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_77.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DUnitMemRangeOfMemKerIdeal
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivationDivisibleOfCocomm
import Definitions.hex_aa.hex_66.Def_ReciprocityTheory_DualLattices_BlockOneMulMulBlockOne
import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvdMulOfGroupLikeVal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_GroupLikeDerivation_exists_isGroupLikeElem
import Theorems.hex_b8.hex_f0.Thm_GlobalTheory_GroupLikeDerivation_inlHom_mul_inrHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv GlobalTheory GlobalTheory.PDivGroup GlobalTheory.PDiv
open GlobalTheory.GroupLikeDerivation (extProd extProd_tmul inlHom inrHom mulHom extendHom inlHom_mul_inrHom
  exists_isGroupLikeElem)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.CokerSharp
namespace GlobalTheory.CompanionTheory.Ar.HT.CokerSharp
theorem _root_.solution {C : Type} [NontriviallyNormedField C] {O : Type} [CommRing O] [Algebra O C]
    (hinj : Function.Injective (algebraMap O C)) (h1 : ∀ o : O, ‖algebraMap O C o‖ ≤ 1)
    (h2 : ∀ z : C, ‖z‖ ≤ 1 → z ∈ (algebraMap O C).range) {q : O} (hq : q ≠ 0) (x : O) :
    q ∣ x ↔ ‖(algebraMap O C q)⁻¹ * algebraMap O C x‖ ≤ 1 := by
  have hq' : algebraMap O C q ≠ 0 := fun h => hq (hinj (by rw [h, map_zero]))
  constructor
  · rintro ⟨z, rfl⟩
    rw [map_mul, inv_mul_cancel_left₀ hq']
    exact h1 z
  · intro h
    obtain ⟨z, hz⟩ := h2 _ h
    refine ⟨z, hinj ?_⟩
    rw [map_mul, hz, mul_inv_cancel_left₀ hq']
end GlobalTheory.CompanionTheory.Ar.HT.CokerSharp
