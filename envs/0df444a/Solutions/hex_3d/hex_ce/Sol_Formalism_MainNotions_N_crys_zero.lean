-- Prove2me | solution 1 for Formalism.MainNotions.N.crys_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:47:28.078666+00:00
-- url     : https://prove2.me/submissions/d6f3958a-7409-4016-a45d-9eb7bb1c9782

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_d7.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseFont
import Theorems.hex_ed.hex_f0.Thm_Formalism_MainNotions_N_subsingleton_tensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    [CommRing O] [Algebra O LL]
variable {PD}
variable {ι : Type} {k : ℕ} (Ms : ι → G →* Matrix (Fin k) (Fin k) LL)
  (hc : ∀ x v, Continuous fun g => (Ms x g).mulVec v)
namespace Formalism.MainNotions.N
theorem _root_.solution (xs : Fin 0 → ι) : IsCrys PD (sumRho Ms xs) := by
  unfold IsCrys
  haveI : Subsingleton ((Fin 0 → Fin k → LL) ⊗[Qp] B) := subsingleton_tensor (V := Fin 0 → Fin k → LL) B
  haveI : Subsingleton ↥(Dcris PD (sumRho Ms xs)) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  have e1 : finrank LL ↥(Dcris PD (sumRho Ms xs)) = 0 := Module.finrank_zero_of_subsingleton
  have e2 : finrank LL (Fin 0 → Fin k → LL) = 0 := Module.finrank_zero_of_subsingleton
  rw [e1, e2, mul_zero]
end Formalism.MainNotions.N
