-- Prove2me | Definitions.hex_00.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_MultiFac
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_MultiFac
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:22:39.596664+00:00
-- url     : https://prove2.me/theorems/00c1943d-fd97-5894-90b3-19bc8b1a9ddc
-- title:
--   Multi Fac
-- statement:
--   Definitions and structural lemmas for Multi Fac, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/MultiFac.lean

import Definitions.hex_b3.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_InnerEq
import Definitions.hex_06.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfIrred
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Z.GSp4Splitting PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD PositivityTheory.Rg.BcB.Desc
noncomputable section
namespace UpperTheory.V.Z.GSp4Splitting.MF
variable {F : Type} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
def Faith (A : Subalgebra ℂ (Module.End ℂ F)) : Prop :=
  ∀ W : Submodule ℂ F, W ≠ ⊥ → (∀ a ∈ A, ∀ x ∈ W, a x ∈ W) → ∀ a ∈ A, (∀ x ∈ W, a x = 0) → a = 0
def Simp (A : Subalgebra ℂ (Module.End ℂ F)) (W : Submodule ℂ F) : Prop :=
  W ≠ ⊥ ∧ (∀ a ∈ A, ∀ x ∈ W, a x ∈ W) ∧ ∀ W' ≤ W, (∀ a ∈ A, ∀ x ∈ W', a x ∈ W') → W' = ⊥ ∨ W' = W
section Glob
variable {ι : Type} [Fintype ι] [DecidableEq ι] {𝔞 : ι → Subalgebra ℂ (Module.End ℂ F)}
  (P : (∀ i, 𝔞 i) →* Module.End ℂ F) (hP : ∀ i (y : 𝔞 i), P (Pi.mulSingle i y) = y.1)
include hP
end Glob
end UpperTheory.V.Z.GSp4Splitting.MF


