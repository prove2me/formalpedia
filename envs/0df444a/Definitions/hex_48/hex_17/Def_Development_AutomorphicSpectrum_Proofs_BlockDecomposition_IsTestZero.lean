-- Prove2me | Definitions.hex_48.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsTestZero
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsTestZero
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T16:16:24.063452+00:00
-- url     : https://prove2.me/theorems/481769d4-20d3-5a2b-a12b-f43808d4cf54
-- title:
--   Is Test Zero
-- statement:
--   Definitions and structural lemmas for Is Test Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsTestZero.lean

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open scoped ContDiff
noncomputable section
namespace GlobalTheory.CompanionTheory.SmoothRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
open Classical in

def ker (U : Subgroup (GL (Fin a) (Af E))) (β : Lie E a → ℂ) (v : GA E a) : ℂ :=
  if GeneralLinearGroup.map (pFin E) v ∈ U then β (toL (GeneralLinearGroup.map (pInf E) v).val) else 0
def tst (U : Subgroup (GL (Fin a) (Af E))) (β : Lie E a → ℂ) (y : GA E a) : ℂ := ker U β y⁻¹
structure IsTest (β : Lie E a → ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ β
  compact : HasCompactSupport β
  support : tsupport β ⊆ invSet E a
def ConjInv (β : Lie E a → ℂ) : Prop :=
  ∀ (k : Kinf E a) (x : Lie E a), β (toL (k.1 * Matrix.of x * star k.1)) = β x
def dTest (X : Lie E a) (β : Lie E a → ℂ) (w : Lie E a) : ℂ :=
  fderiv ℝ β w (toL (Matrix.of w * Matrix.of X))
end GlobalTheory.CompanionTheory.SmoothRep


