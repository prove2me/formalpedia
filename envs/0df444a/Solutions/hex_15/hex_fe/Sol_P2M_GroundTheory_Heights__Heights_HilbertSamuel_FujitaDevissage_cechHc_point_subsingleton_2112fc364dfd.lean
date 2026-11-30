-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_FujitaDevissage_cechHc_point_subsingleton_2112fc364dfd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:18:52.834752+00:00
-- url     : https://prove2.me/submissions/4208bb1a-2c11-46ef-9da2-bc4031d15789

import Mathlib
import Definitions.hex_ea.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFujitaOne
import Definitions.hex_f1.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StFujitaDevissage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FujitaDevissage
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.FujitaDevissage
theorem _root_.solution {M : Type} [AddCommGroup M] [Module (MRingOver ℚ pointIdx) M] [Module ℚ M]
    [IsScalarTower ℚ (MRingOver ℚ pointIdx) M] (𝓜 : (Unit → ℤ) → Submodule ℚ M) (d : Unit → ℤ) (i : ℕ)
    (hi : 1 ≤ i) : Subsingleton (KH.cechHc pointIdx 𝓜 d i) := by
  have hempty : IsEmpty (KH.Cell Unit pointIdx i) := by
    refine ⟨fun I => ?_⟩
    have h : ∑ k, ((I.1 k).card - 1) = 0 :=
      Finset.sum_eq_zero fun k _ => Nat.sub_eq_zero_of_le (Finset.card_le_one_of_subsingleton _)
    have := I.2.2
    omega
  have : Subsingleton (KH.CechC ℚ pointIdx M i) := ⟨fun f g => funext fun I => (IsEmpty.false I).elim⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [Subsingleton.elim x y]
end GroundTheory.Heights₂.Heights.HilbertSamuel.FujitaDevissage
