-- Prove2me | Definitions.hex_bb.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LeviRepParabolicChar
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LeviRepParabolicChar
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:37:00.563201+00:00
-- url     : https://prove2.me/theorems/bbd4b6ee-a73a-5aef-9282-4c10dc6fce78
-- title:
--   Levi Rep Parabolic Char
-- statement:
--   Definitions and structural lemmas for Levi Rep Parabolic Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LeviRepParabolicChar.lean

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_92.hex_89.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__UnlinkedProductIrreducible_fff344d9bb1525d2
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_22.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsKillTensor
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil
noncomputable section
open scoped TensorProduct
namespace GlobalTheory.EigenFactor
section Avg
variable {H W W' : Type} [Group H] [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
def avgOp (σ : Representation ℂ H W) (θ : H →* ℂˣ) (U : Subgroup H) [Fintype (H ⧸ U)] : W →ₗ[ℂ] W :=
  ∑ q : H ⧸ U, (((θ q.out)⁻¹ : ℂˣ) : ℂ) • σ q.out
end Avg
section Tensor
variable {β : Type} [Fintype β] [DecidableEq β] {Γ X : β → Type} [∀ j, Group (Γ j)] [∀ j, AddCommGroup (X j)]
  [∀ j, Module ℂ (X j)]
end Tensor
end GlobalTheory.EigenFactor


