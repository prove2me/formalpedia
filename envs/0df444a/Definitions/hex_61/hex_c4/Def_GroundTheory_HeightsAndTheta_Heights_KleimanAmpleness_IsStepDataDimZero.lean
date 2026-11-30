-- Prove2me | Definitions.hex_61.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsStepDataDimZero
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsStepDataDimZero
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T23:06:34.769166+00:00
-- url     : https://prove2.me/theorems/61c4cffc-c82e-5ac3-b7ca-f9546d92e840
-- title:
--   Is Step Data Dim Zero
-- statement:
--   Definitions and structural lemmas for Is Step Data Dim Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsStepDataDimZero.lean

import Mathlib
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver cechHc quotPart)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
open IndefiniteRowSideFullHecke.Kleiman2 (pnIdx pnField pnPt) in

theorem isStepData_dimZero (F : Type) [Field F] :
    IndefiniteRowSideFullHecke.Kleiman2.IsStepData F (pnPt F 0) () 0 0 (1 / 2) 2 1 1 1 := by
  refine ⟨IndefiniteRowSideFullHecke.Kleiman2.isModelWithBase_pnPt F 0, IndefiniteRowSideFullHecke.Kleiman2.relDim_pnPt F 0, IndefiniteRowSideFullHecke.Kleiman2.isNef_zero F _,
    by norm_num, by norm_num, by norm_num, le_rfl, ?_, one_ne_zero⟩
  have e : IndefiniteRowSideFullHecke.Kleiman2.stepL () (0 : Unit → ℤ) 2 1 - ((1 : ℕ) : ℤ) • IndefiniteRowSideFullHecke.Kleiman2.baseDeg () = 0 := by
    funext k
    simp [IndefiniteRowSideFullHecke.Kleiman2.stepL, IndefiniteRowSideFullHecke.Kleiman2.baseDeg]
  rw [e]
  simp only [ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.secOver, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mulRight_apply,
    Subalgebra.mem_toSubmodule]
  intro c _
  simp
def ClaimVanishDimZero.Statement : Prop :=
  ∀ (F : Type) [Field F] (K : Type) [Fintype K] [LinearOrder K] (ι : K → Type) [∀ k, Fintype (ι k)]
    [∀ k, LinearOrder (ι k)] (Ω : Type) [Field Ω] [Algebra F Ω] (y : (Σ k, ι k) → Ω) (k₀ : K) (μ : K → ℤ)
    (r : ℚ) (a : ℕ) (m : ℤ) (c₁ : ℕ) (σ : Ω),
    IndefiniteRowSideFullHecke.Kleiman2.IsStepData F y k₀ 0 μ r a m c₁ σ →
    ∃ c₀ : ℕ, ∀ b c : ℕ, c₀ ≤ c →
      Subsingleton (cechHc ι (quotPart F (mIdealOver F y))
        (b • IndefiniteRowSideFullHecke.Kleiman2.stepL k₀ μ a m + c • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀) 1)
example (F : Type) [Field F] (h : ClaimVanishDimZero.Statement) :=
  h F Unit (IndefiniteRowSideFullHecke.Kleiman2.pnIdx 0) (IndefiniteRowSideFullHecke.Kleiman2.pnField F 0) (IndefiniteRowSideFullHecke.Kleiman2.pnPt F 0) () 0 (1 / 2) 2 1 1 1
    (isStepData_dimZero F)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


