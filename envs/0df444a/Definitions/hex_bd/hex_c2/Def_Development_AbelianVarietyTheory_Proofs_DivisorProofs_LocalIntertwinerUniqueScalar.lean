-- Prove2me | Definitions.hex_bd.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIntertwinerUniqueScalar
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIntertwinerUniqueScalar
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:32:50.485687+00:00
-- url     : https://prove2.me/theorems/bdc237e5-0fd3-57a7-ab59-6a5a6caa323c
-- title:
--   Local Intertwiner Unique Scalar
-- statement:
--   Definitions and structural lemmas for Local Intertwiner Unique Scalar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalIntertwinerUniqueScalar.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ed.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingTrRep
import Definitions.hex_2c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveHomogeneousOperatorLinear
import Definitions.hex_65.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergInnerPreserving
import Definitions.hex_48.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLinearOperatorL2Isometry
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeilTr MeasureTheory
open scoped Matrix ENNReal
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.CompactOpenLattice
open Filter Topology GlobalTheory.SchurLin ComplexConjugate
section Lat
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {κ : Type} [Fintype κ]
def vlat (ψ : AddChar K ℂ) (t : K) : AddSubgroup (κ → K) where
  carrier := {x | ∀ i, x i ∈ dualBall ψ t}
  zero_mem' := fun _ => (dualBall ψ t).zero_mem
  add_mem' := fun ha hb i => (dualBall ψ t).add_mem (ha i) (hb i)
  neg_mem' := fun ha i => (dualBall ψ t).neg_mem (ha i)
end Lat
section Gen
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
def cosetInd (U : AddSubgroup V) (q : V ⧸ U) : V → ℂ := fun Y => (U : Set V).indicator 1 (Y + -q.out)
variable (Q : (V → ℂ) → (V → ℂ) → ℂ)
end Gen
section Loc
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Invertible (2 : K)] {κ : Type} [Fintype κ]
end Loc
section Main
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Invertible (2 : K)] {κ : Type} [Fintype κ]
end Main
end GlobalTheory.CompactOpenLattice


