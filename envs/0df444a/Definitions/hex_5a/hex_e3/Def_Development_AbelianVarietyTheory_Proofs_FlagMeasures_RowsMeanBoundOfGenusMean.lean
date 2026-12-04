-- Prove2me | Definitions.hex_5a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsMeanBoundOfGenusMean
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsMeanBoundOfGenusMean
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T03:35:18.464484+00:00
-- url     : https://prove2.me/theorems/5ae30078-c2a4-5fda-a6a7-931a02d60d3b
-- title:
--   Rows Mean Bound Of Genus Mean
-- statement:
--   Definitions and structural lemmas for Rows Mean Bound Of Genus Mean, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowsMeanBoundOfGenusMean.lean

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_c7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsGenusWeightedSumComparisonStatement
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BaseLatticeConstructionHoldsStatement
import Definitions.hex_5c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatsDiscStable
import Definitions.hex_e8.hex_1f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.HermitianLatticesTheory GlobalTheory.Mass
namespace GlobalTheory.RowsMean
section General
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
end General
end GlobalTheory.RowsMean
namespace GlobalTheory.RowsMean
section General
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
def stabEquiv (h : V →ₗ⋆[K] V →ₗ[K] K) (M : Submodule (𝓞 K) V) :
    MulAction.stabilizer (isom h) M ≃ Formalism.ThetaLiftIndependence.autL h M where
  toFun g := ⟨g.1.1, g.1.2, g.2⟩
  invFun a := ⟨⟨a.1, a.2.1⟩, a.2.2⟩
  left_inv g := rfl
  right_inv a := rfl
end General
end GlobalTheory.RowsMean
namespace GlobalTheory.RowsMean
end GlobalTheory.RowsMean
namespace GlobalTheory.TypeAsm
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.TypeAsm


