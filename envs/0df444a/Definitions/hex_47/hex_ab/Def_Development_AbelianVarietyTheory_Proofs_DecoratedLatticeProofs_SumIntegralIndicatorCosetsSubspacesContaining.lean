-- Prove2me | Definitions.hex_47.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumIntegralIndicatorCosetsSubspacesContaining
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumIntegralIndicatorCosetsSubspacesContaining
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T10:47:10.593314+00:00
-- url     : https://prove2.me/theorems/47ab8815-2a9b-58d4-9f0e-01a767d8d9ec
-- title:
--   Sum Integral Indicator Cosets Subspaces Containing
-- statement:
--   Definitions and structural lemmas for Sum Integral Indicator Cosets Subspaces Containing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SumIntegralIndicatorCosetsSubspacesContaining.lean

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
namespace GlobalTheory.ParHecke.CosetSubL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n m : Type} [Fintype n] [DecidableEq n]
def projE (F : Type) [Field F] (s : Finset n) : Matrix n n F := diagonal fun i => if i ∈ s then 1 else 0
abbrev red {a b : Type} (M : Matrix a b 𝒪[k]) : Matrix a b 𝓀[k] := M.map (IsLocalRing.residue 𝒪[k])
abbrev inc {a b : Type} (M : Matrix a b 𝒪[k]) : Matrix a b k := M.map (algebraMap 𝒪[k] k)
abbrev incG (κ : GL n 𝒪[k]) : GL n k := GeneralLinearGroup.map (algebraMap 𝒪[k] k) κ
def rowKer (s : Finset n) (κ : GL n 𝒪[k]) : Submodule 𝓀[k] (n → 𝓀[k]) :=
  LinearMap.ker (projE 𝓀[k] s * red (κ⁻¹).1).mulVecLin
end GlobalTheory.ParHecke.CosetSubL
namespace GlobalTheory.ParHecke.CosetSubL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n m : Type} [Fintype n] [DecidableEq n]
end GlobalTheory.ParHecke.CosetSubL
end


