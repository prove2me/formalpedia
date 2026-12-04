-- Prove2me | Definitions.hex_af.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DataBoundOfHalfFlip
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DataBoundOfHalfFlip
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T16:57:03.366816+00:00
-- url     : https://prove2.me/theorems/afa0e7f2-a6b1-5174-a81b-f49c63c5c9d8
-- title:
--   Data Bound Of Half Flip
-- statement:
--   Definitions and structural lemmas for Data Bound Of Half Flip, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DataBoundOfHalfFlip.lean

import Mathlib
import Definitions.hex_a2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSzNonneg
import Definitions.hex_f9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoefficientBound
import Definitions.hex_e7.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatIntegrandFlippedTensorLocallyConstantCompact
import Definitions.hex_f6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralUnfoldingVariablesMemFieldRange
import Definitions.hex_c1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicScalarBase
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
noncomputable section
namespace GlobalTheory.ArchTens.Unfold
open GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.RootEx GlobalTheory.FunObj GlobalTheory.SumSize Formalism.BasicNotions
section Integral
variable {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
end Integral
section Local
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end Local
section Grid
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {D : D7} (σ : D.what₂.LL →+* ℂ)
def IsDiag (G : Grid k) (ϖ : kˣ) (a : ℕ) (g : G.VertexGroup) : Prop :=
  ∀ X, ∃ κ : Fin (G.rank X) → ℕ, g X = diagGL (fun i => ϖ ^ κ i) ∧ ∀ i, κ i ≤ a
variable [MeasurableSpace k] [BorelSpace k]
end Grid
end GlobalTheory.ArchTens.Unfold
namespace GlobalTheory.ArchTens.Unfold
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.SumSize GlobalTheory.RowClaim GlobalTheory.RowTest
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw
  GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil}
end GlobalTheory.ArchTens.Unfold
end


