-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnfoldingAlt.locHeight_ti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:28.47522+00:00
-- url     : https://prove2.me/submissions/32ca719a-a738-4374-83dc-f010d693857d

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_25.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModerateGrowthCompTransposeInv
import Theorems.hex_03.hex_83.Thm_GroundTheory_Automorphic_AutomorphicForm_locHeight_le
import Theorems.hex_1f.hex_f1.Thm_GroundTheory_Automorphic_AutomorphicForm_norm_apply_le_locHeight
import Theorems.hex_a0.hex_33.Thm_GroundTheory_Automorphic_AutomorphicForm_norm_inv_apply_le_locHeight
import Theorems.hex_8c.hex_4e.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_locHeight


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt
namespace GlobalTheory.CompanionTheory.UnfoldingAlt
theorem _root_.solution {E : Type*} [NormedField E] {n : ℕ} (g : GL (Fin n) E) :
    locHeight (ti g) = locHeight g := by
  have hv : ∀ i j, ((ti g : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) i j =
      ((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) j i := fun _ _ => rfl
  have hi : ∀ i j, (((ti g)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) i j =
      (g : Matrix (Fin n) (Fin n) E) j i := fun _ _ => rfl
  refine le_antisymm (locHeight_le (one_le_locHeight g) (fun i j => ?_) fun i j => ?_)
    (locHeight_le (one_le_locHeight _) (fun i j => ?_) fun i j => ?_)
  · rw [hv]; exact norm_inv_apply_le_locHeight g j i
  · rw [hi]; exact norm_apply_le_locHeight g j i
  · rw [← hi]; exact norm_inv_apply_le_locHeight (ti g) j i
  · rw [← hv]; exact norm_apply_le_locHeight (ti g) j i
end GlobalTheory.CompanionTheory.UnfoldingAlt
