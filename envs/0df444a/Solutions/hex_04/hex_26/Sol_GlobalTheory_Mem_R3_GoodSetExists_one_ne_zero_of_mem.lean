-- Prove2me | solution 1 for GlobalTheory.Mem.R3.GoodSetExists.one_ne_zero_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:48:38.833655+00:00
-- url     : https://prove2.me/submissions/ede5f953-6e14-4581-a33c-cf61a1e579ee

import Mathlib
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_d0.hex_61.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemLevelOfLocalDepth
import Definitions.hex_5c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NatCardCodeWordStagesFiniteGroupEq
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCentralIdempotentOfGoodSeriesIdempotent
import Definitions.hex_5f.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumIrrCharOneMulIrrCharColumnOrthogonalityStatement
import Definitions.hex_fc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassFunctionActsByScalarOnIrrCharStatement
import Definitions.hex_50.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CentralIdempotentEqSumCharacterIdempotentsStatement
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsIrrCharCompMemComplexIrrCharSetStatement
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsIrrCharRealiseOfPrimitiveRootCardStatement
import Definitions.hex_2c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsIrrCharMemClosurePrimitiveRootCardStatement
import Definitions.hex_51.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGoodCharacterSetIdempotentCoeffCoefficient

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.GoodSetExists
variable {G : Type} [Group G] [Fintype G]
namespace GlobalTheory.Mem.R3.GoodSetExists
theorem _root_.solution (ψ : G → ℂ) (h : ψ ∈ Formalism.L2.Col.gxIrrSet (G := G) ℂ) : ψ 1 ≠ 0 := by
  obtain ⟨n, ρ, hρ, rfl⟩ := h
  intro e
  rw [Representation.char_one, Nat.cast_eq_zero, Module.finrank_zero_iff] at e
  exact (bot_ne_top (α := Subrepresentation ρ)) (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
end GlobalTheory.Mem.R3.GoodSetExists
