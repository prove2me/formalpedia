-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.inv_apply_mem_integer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:43:44.265331+00:00
-- url     : https://prove2.me/submissions/0f856fd9-47a7-46c5-845b-96a5f6e9ec55

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_7b.hex_df.Def_GroundTheory_AutomorphicForms_CuspidalAdmissible
import Definitions.hex_d8.hex_7c.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellChar
import Theorems.hex_ee.hex_cd.Thm_GroundTheory_Automorphic_Parabolic_det_of_mem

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
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set MeasureTheory Cartan
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable (γ : Fin n → ℕ) (T : Fin n → Fin n → Prop) [DecidableRel T]
variable {γ T}
variable (hT : ∀ i j, T i j → γ i < γ j)
include hT
variable {U : Subgroup (GL (Fin n) F)} (hU : IsPatternGroup (F := F) (T := T) U)
include hU
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {g : GL (Fin n) F} (hg : g ∈ U)
    (hint : ∀ i j, (g : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F]) (i j : Fin n) :
    ((g⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F] := by
  have hdet := det_of_mem hT hU hg
  have hinv : ((g⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
      (g : Matrix (Fin n) (Fin n) F).adjugate := by
    rw [Matrix.coe_units_inv, Matrix.inv_def, hdet, Ring.inverse_one, one_smul]
  let M' : Matrix (Fin n) (Fin n) 𝒪[F] := fun i j => ⟨(g : Matrix (Fin n) (Fin n) F) i j, hint i j⟩
  have hM : (𝒪[F]).subtype.mapMatrix M' = (g : Matrix (Fin n) (Fin n) F) := by
    ext i j
    rfl
  rw [hinv, ← hM, ← RingHom.map_adjugate]
  exact (M'.adjugate i j).2
end GroundTheory.Automorphic.Parabolic
