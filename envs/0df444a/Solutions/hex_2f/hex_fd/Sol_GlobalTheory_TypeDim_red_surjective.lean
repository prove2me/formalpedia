-- Prove2me | solution 1 for GlobalTheory.TypeDim.red_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:32:25.027242+00:00
-- url     : https://prove2.me/submissions/39a89906-ec53-45c9-811f-f4cec46bb9f6

import Mathlib
import Definitions.hex_e3.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DepthZeroGoodLines
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_bd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIntegralFacts
import Definitions.hex_75.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerSpaceDimFiniteGLLeOne
import Definitions.hex_68.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvAtParabNeZero
import Theorems.hex_2e.hex_44.Thm_GlobalTheory_TypeDim_red_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.CuspidalSupportClasses ValuativeRel
open scoped TensorProduct
open GlobalTheory GlobalTheory.TypeDim
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {r t : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {σ : Representation ℂ (GL (Fin r) k) V} {χW χV : kˣ →* ℂˣ}
namespace GlobalTheory.TypeDim
theorem _root_.solution (n : ℕ) : Function.Surjective (red k n) := by
  intro g
  let M : Matrix (Fin n) (Fin n) 𝒪[k] := fun i j =>
    Function.surjInv (IsLocalRing.residue_surjective (R := 𝒪[k])) (g.val i j)
  have hM : M.map (IsLocalRing.residue 𝒪[k]) = g.val := by
    ext i j
    exact Function.surjInv_eq (IsLocalRing.residue_surjective (R := 𝒪[k])) _
  have hdet : IsUnit M.det := by
    apply IsUnit.of_map (IsLocalRing.residue 𝒪[k])
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hM]
    exact Matrix.isUnits_det_units g
  refine ⟨((Matrix.isUnit_iff_isUnit_det M).mpr hdet).unit, ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [red_val]
  exact Function.surjInv_eq (IsLocalRing.residue_surjective (R := 𝒪[k])) _
end GlobalTheory.TypeDim
