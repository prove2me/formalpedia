-- Prove2me | Definitions.hex_7e.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_FixPSmul
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_FixPSmul
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T18:29:56.5687+00:00
-- url     : https://prove2.me/theorems/7eb04032-5a23-5147-84f2-b7388159c667
-- title:
--   Fix PSmul
-- statement:
--   Definitions and structural lemmas for Fix PSmul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/LocalOrbitCounts/FixPSmul.lean

import Definitions.hex_1b.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_NormOneIsCoboundaryUnramifiedQuadratic
import Definitions.hex_ad.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_WTrans
import Definitions.hex_18.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_Descent
import Definitions.hex_49.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_SplitUnitElements_SplitS
import Definitions.hex_04.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_SplitUnitElements_Fst
import Definitions.hex_dc.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_SplitUnitElements_Imports
import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
section
variable {O : Type} [CommRing O] {K : Type} [Field K] [Algebra O K] {Δ τ : K}
variable (Δ) in
def cmb (s : K) (a b : Etau K τ) : EL Δ τ := ⟨⟨a.re, s * b.re⟩, ⟨a.im, s * b.im⟩⟩
variable (O Δ) in
def Phi (g s : K) (S : Set (Etau K τ)) : Set (Sp Δ τ) :=
  {x | IsInt O (g • x.1) ∧ ∃ a ∈ S, ∃ b ∈ S, x.2 = cmb Δ s a b}
variable [IsDomain O] [IsDiscreteValuationRing O]
end


