-- Prove2me | solution 1 for GlobalTheory.Unf.Model.chain_inhabited
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T05:42:47.405494+00:00
-- url     : https://prove2.me/submissions/c3ea744c-35c9-4ae0-b390-a4b0f09acc16

import Mathlib
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_cc.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TraceInverseGramConjSmulEq
import Theorems.hex_14.hex_c3.Thm_GlobalTheory_Unf_Inhab_exists_chain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.Model
variable {D : D7}
open GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule
variable {ρ : ℕ} {B : BesLev D ρ} {L' : HSp D} {ζ' : Fin L'.rank → D.host.E} (l : Link B L' ζ')
namespace GlobalTheory.Unf.Model
theorem _root_.solution (D : D7) : ∃ (ψ : AddChar (AF D.host.F) ℂ) (T : HSp D) (B : BesLev D 1) (c : Chain ψ T 1 B),
    0 < B.A.rank ∧ 0 < T.rank ∧ ∃ Φ : c.Data, c.IsTheta Φ ∧ GlobalTheory.Unf.Inhab.AllNonzero c Φ := by
  obtain ⟨⟨ψ, hψ⟩, h⟩ := GlobalTheory.Unf.Inhab.exists_chain D
  obtain ⟨T, B, c, h1, h2, -, h3⟩ := (h ψ hψ).1
  exact ⟨ψ, T, B, c, h1, h2, h3⟩
end GlobalTheory.Unf.Model
