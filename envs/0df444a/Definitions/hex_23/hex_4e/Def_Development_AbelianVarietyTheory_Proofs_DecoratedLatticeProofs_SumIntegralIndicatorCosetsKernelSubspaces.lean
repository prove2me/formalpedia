-- Prove2me | Definitions.hex_23.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumIntegralIndicatorCosetsKernelSubspaces
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumIntegralIndicatorCosetsKernelSubspaces
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T10:45:28.742362+00:00
-- url     : https://prove2.me/theorems/234e77eb-8e78-5e1e-a3ac-aaa6c33882af
-- title:
--   Sum Integral Indicator Cosets Kernel Subspaces
-- statement:
--   Definitions and structural lemmas for Sum Integral Indicator Cosets Kernel Subspaces, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SumIntegralIndicatorCosetsKernelSubspaces.lean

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
namespace GlobalTheory.ParHecke.CosetSub
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {D D' : Type} [Fintype D] [DecidableEq D]
def projE (F : Type) [Field F] (s : Finset D) : Matrix D D F := diagonal fun i => if i ∈ s then 1 else 0
abbrev red {m n : Type} (M : Matrix m n 𝒪[k]) : Matrix m n 𝓀[k] := M.map (IsLocalRing.residue 𝒪[k])
abbrev inc {m n : Type} (M : Matrix m n 𝒪[k]) : Matrix m n k := M.map (algebraMap 𝒪[k] k)
abbrev incG (κ : GL D 𝒪[k]) : GL D k := GeneralLinearGroup.map (algebraMap 𝒪[k] k) κ
def colSp (s : Finset D) (κ : GL D 𝒪[k]) : Submodule 𝓀[k] (D → 𝓀[k]) :=
  LinearMap.range (red κ.1 * projE 𝓀[k] s).mulVecLin
end GlobalTheory.ParHecke.CosetSub
end


