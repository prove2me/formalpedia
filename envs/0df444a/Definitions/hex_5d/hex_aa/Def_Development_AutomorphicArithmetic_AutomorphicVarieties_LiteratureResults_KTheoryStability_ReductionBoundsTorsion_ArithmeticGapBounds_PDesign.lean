-- Prove2me | Definitions.hex_5d.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PDesign
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PDesign
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T15:44:26.192342+00:00
-- url     : https://prove2.me/theorems/5daae166-fefa-58e7-9323-7d6d4934273e
-- title:
--   PDesign
-- statement:
--   Definitions and structural lemmas for PDesign, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PDesign.lean

import Mathlib
import Definitions.hex_30.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AEConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace PositivityTheory.KB.SpectralGap.DesignMultiplication
open Finset
def rmul {Γ : Type*} [Group Γ] (H : Subgroup Γ) (k : Γ) :
    Quotient (QuotientGroup.rightRel H) ≃ Quotient (QuotientGroup.rightRel H) where
  toFun := Quotient.map' (· * k) (fun a b hab => by
    rw [QuotientGroup.rightRel_apply] at hab ⊢
    convert hab using 1; group)
  invFun := Quotient.map' (· * k⁻¹) (fun a b hab => by
    rw [QuotientGroup.rightRel_apply] at hab ⊢
    convert hab using 1; group)
  left_inv := fun c => by
    induction c using Quotient.inductionOn' with
    | h a => simp [Quotient.map'_mk'']
  right_inv := fun c => by
    induction c using Quotient.inductionOn' with
    | h a => simp [Quotient.map'_mk'']
end PositivityTheory.KB.SpectralGap.DesignMultiplication
namespace PositivityTheory.KB.SpectralGap
end PositivityTheory.KB.SpectralGap


