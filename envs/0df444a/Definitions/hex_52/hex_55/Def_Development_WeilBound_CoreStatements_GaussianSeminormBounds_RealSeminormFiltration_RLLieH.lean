-- Prove2me | Definitions.hex_52.hex_55.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieH
-- name    : Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieH
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T16:29:27.444966+00:00
-- url     : https://prove2.me/theorems/52558083-838a-5ff3-b9ca-ab2b566d3ec7
-- title:
--   RLLie H
-- statement:
--   Definitions and structural lemmas for RLLie H, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLLieH.lean

import Mathlib
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical Real
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift Complex MvPolynomial
namespace PositivityTheory.RL.Up
section Tensor
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
def atL (w : ι) : Module.End ℂ V →ₗ[ℂ] Module.End ℂ (⨂[ℂ] _ : ι, V) :=
  (PiTensorProduct.mapMultilinear ℂ (fun _ : ι => V) fun _ => V).toLinearMap (fun _ => LinearMap.id) w
end Tensor
variable {P Q R S : ℕ}
def eps : Ix R S → ℝ := Sum.elim (fun _ => 1) fun _ => -1
def cu (Y : Mat R S) (j : Ln P Q R S × Bool) : Matrix (Ix P Q) (Ix R S) ℂ :=
  (if j.2 then 1 else I) • (Matrix.single j.1.1 j.1.2 (1 : ℂ) * Yᵀ)
def cv (j : Ln P Q R S × Bool) : Matrix (Ix P Q) (Ix R S) ℂ :=
  (((eps j.1.1 * eps j.1.2 / 2 : ℝ) : ℂ) * if j.2 then I else -1) • Matrix.single j.1.1 j.1.2 1
def sw (P Q R S : ℕ) : Pol R S P Q ≃ₐ[ℂ] Pol P Q R S := renameEquiv ℂ (Equiv.prodComm _ _)
end PositivityTheory.RL.Up
namespace PositivityTheory.RL
open Up
end PositivityTheory.RL
end


