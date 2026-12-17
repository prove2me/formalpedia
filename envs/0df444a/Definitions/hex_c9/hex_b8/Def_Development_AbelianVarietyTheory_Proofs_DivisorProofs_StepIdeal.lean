-- Prove2me | Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepIdeal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepIdeal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:12:02.846621+00:00
-- url     : https://prove2.me/theorems/c9b8a92a-9f5d-5791-925b-11e3d7715c64
-- title:
--   Step Ideal
-- statement:
--   Definitions and structural lemmas for Step Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StepIdeal.lean

import Mathlib
import Definitions.hex_b4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepLatZero
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.LieHt
namespace GlobalTheory.LieRead
variable {D : D7} (O : Setup D) {K : Type} [Field K] [NumberField K] (F : SemiFib K)
open Classical in

def stepVec (τ : D.host.E →+* ℂ) (j : ℕ) : Fin F.P₀.g → K := fun p =>
  if ∃ x : Letter O.S.Dw, x.1 = τ ∧ (x.2 : ℕ) = j ∧ (letters O.S.Dw)[(p : ℕ)]? = some x then 1 else 0
def stepCoef (τ : D.host.E →+* ℂ) (j : ℕ) : (Fin F.P₀.g → K) →ₗ[K] K :=
  ∑ p, stepVec O F τ j p • (LinearMap.proj p : (Fin F.P₀.g → K) →ₗ[K] K)
def stepIdeal (τ : D.host.E →+* ℂ) (i : ℕ) : Submodule (𝓞 K) K :=
  (stepLat O F τ (i + 1)).map ((stepCoef O F τ i).restrictScalars (𝓞 K))
def stepGrSq (h : HermFam K (Fin F.P₀.g → K)) (τ : D.host.E →+* ℂ) (i : ℕ) (σ : K →+* ℂ) : ℝ :=
  (h.gram σ fun j : Fin (i + 1) => stepVec O F τ j).det.re / (h.gram σ fun j : Fin i => stepVec O F τ j).det.re
open Classical in

def stepGrDeg (h : HermFam K (Fin F.P₀.g → K)) (τ : D.host.E →+* ℂ) (i : ℕ) : ℝ :=
  if ha : ∃ a ∈ stepIdeal O F τ i, a ≠ 0 then
    (Real.log ((Submodule.span (𝓞 K) {ha.choose}).toAddSubgroup.relIndex (stepIdeal O F τ i).toAddSubgroup : ℝ) -
      ∑ σ : K →+* ℂ, Real.log ‖σ ha.choose‖ - (1 / 2) * ∑ σ : K →+* ℂ, Real.log (stepGrSq O F h τ i σ)) /
      Module.finrank ℚ K
  else 0
end GlobalTheory.LieRead
end


