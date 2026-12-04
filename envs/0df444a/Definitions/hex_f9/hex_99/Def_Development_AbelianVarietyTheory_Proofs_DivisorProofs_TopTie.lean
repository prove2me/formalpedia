-- Prove2me | Definitions.hex_f9.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopTie
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopTie
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T16:41:20.509993+00:00
-- url     : https://prove2.me/theorems/f9998817-13dc-5d1a-ae4e-19f1b625c95b
-- title:
--   Top Tie
-- statement:
--   Definitions and structural lemmas for Top Tie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopTie.lean

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegIdxOfIsStd
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open Formalism.DivisionValues (vw)
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.CMVal (IsHeckeL)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.SqTop
open GlobalTheory.ConstRatio (NegIdx Factor)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SqTower
variable {D : D7} {T : Type} {Lc : LevCh D T} {sc : GlobalTheory.ChiGrid.Consts}
def TopTie (G : GridData Lc sc) (i j : Fin D.R.m) {WW : HSp D}
    (X : Tri T (G.V (.grid (i + 1) (j + 1))) (G.V (.grid i j)) WW) : Prop :=
  (G.V (.grid i (j + 1))).rank + (G.V (.grid (i + 1) j)).rank = WW.rank ∧
    (∃ (ι₁ : (G.V (.grid i (j + 1))).V →ₗ[D.host.E] WW.V) (ι₂ : (G.V (.grid (i + 1) j)).V →ₗ[D.host.E] WW.V),
      Formalism.BasicNotions.HSpace.IsIsomEmb (G.V (.grid i (j + 1))) WW ι₁ ∧ Formalism.BasicNotions.HSpace.IsIsomEmb (G.V (.grid (i + 1) j)) WW ι₂ ∧
      (∀ x y, WW.hD (ι₁ x) (ι₂ y) = 0) ∧
      ∀ z : WW.V, WW.frame.equivFun z ∈ X.rW.Λ ↔ ∃ x y, (G.V (.grid i (j + 1))).frame.equivFun x ∈ G.Λ (.grid i (j + 1)) ∧
        (G.V (.grid (i + 1) j)).frame.equivFun y ∈ G.Λ (.grid (i + 1) j) ∧ z = ι₁ x + ι₂ y) ∧
    X.rA.Λ = G.Λ (.grid (i + 1) (j + 1)) ∧ X.rA'.Λ = G.Λ (.grid i j)
end GlobalTheory.SqTower
end


