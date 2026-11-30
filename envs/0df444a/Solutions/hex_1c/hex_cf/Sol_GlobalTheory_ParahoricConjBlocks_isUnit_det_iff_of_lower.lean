-- Prove2me | solution 1 for GlobalTheory.ParahoricConjBlocks.isUnit_det_iff_of_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:32:52.192031+00:00
-- url     : https://prove2.me/submissions/0688c5f4-252d-4254-8ca4-3a9892fc558c

import Mathlib
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_4d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValTwoBlockParahoricInfTorusConjBlockwise
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf



set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
noncomputable section
open GlobalTheory GlobalTheory.ParahoricConjBlocks
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.ParahoricConjBlocks
theorem _root_.solution {R : Type} [CommRing R] [IsLocalRing R] {A D : Type} [Fintype A] [DecidableEq A]
    [Fintype D] [DecidableEq D] (N : Matrix (A ⊕ D) (A ⊕ D) R)
    (hN : ∀ i j, N (.inr i) (.inl j) ∈ IsLocalRing.maximalIdeal R) :
    IsUnit N.det ↔ IsUnit N.toBlocks₁₁.det ∧ IsUnit N.toBlocks₂₂.det := by
  simp only [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det, RingHom.mapMatrix_apply]
  have e : N.map (IsLocalRing.residue R) = fromBlocks (N.toBlocks₁₁.map (IsLocalRing.residue R))
      (N.toBlocks₁₂.map (IsLocalRing.residue R)) 0 (N.toBlocks₂₂.map (IsLocalRing.residue R)) := by
    ext (i | i) (j | j) <;> simp [IsLocalRing.residue_eq_zero_iff, hN, toBlocks₁₁, toBlocks₁₂, toBlocks₂₂]
  rw [e, det_fromBlocks_zero₂₁, mul_ne_zero_iff]
end GlobalTheory.ParahoricConjBlocks
