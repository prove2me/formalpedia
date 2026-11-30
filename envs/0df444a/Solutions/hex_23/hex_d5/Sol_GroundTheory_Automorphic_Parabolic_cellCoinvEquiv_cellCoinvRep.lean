-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.cellCoinvEquiv_cellCoinvRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:27:33.018141+00:00
-- url     : https://prove2.me/submissions/59b3a56b-89d8-4f31-ad86-321633055094

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_7b.hex_df.Def_GroundTheory_AutomorphicForms_CuspidalAdmissible
import Definitions.hex_6d.hex_ff.Def_GroundTheory_AutomorphicForms_JacquetAdmissible
import Definitions.hex_d9.hex_40.Def_GroundTheory_AutomorphicForms_GeometricLemmaCharacters
import Theorems.hex_0f.hex_60.Thm_GroundTheory_Automorphic_Parabolic_cellCoinvEquiv_mk
import Theorems.hex_ff.hex_e7.Thm_GroundTheory_Automorphic_Parabolic_levJacquetAction_mk
import Theorems.hex_ae.hex_5d.Thm_GroundTheory_Automorphic_Parabolic_cellCoinvRep_mk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set DoubleCoset Filter
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β γ : Fin n → ℕ} {w : Equiv.Perm (Fin n)} {W : Type*} [AddCommGroup W] [Module ℂ W]
  (σ : Representation ℂ (levi F n β) W)
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (b : cellLeviParabolic F β γ w)
    (x : Representation.Coinvariants (cellRepA β γ w σ)) :
    cellCoinvEquiv β γ w σ (cellCoinvRep σ b x) =
      sqrtModular F n β (permConj F β w (Subgroup.inclusion cellLeviParabolic_le_blockUpper b)) •
        levJacquetAction β σ (γ ∘ ⇑w⁻¹) (cellInnerHom β γ w b) (cellCoinvEquiv β γ w σ x) := by
  obtain ⟨v, rfl⟩ := Representation.Coinvariants.mk_surjective _ x
  rw [cellCoinvRep_mk, cellCoinvEquiv_mk, cellCoinvEquiv_mk, levJacquetAction_mk, ← map_smul]
  rfl
end GroundTheory.Automorphic.Parabolic
