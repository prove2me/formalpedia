-- Prove2me | Definitions.hex_52.hex_a3.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateDatumStatement
-- name    : Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateDatumStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:57:23.897886+00:00
-- url     : https://prove2.me/theorems/52a36cb3-21ab-4af1-9771-880d49ed69af
-- title:
--   Hodge Tate Datum Statement
-- statement:
--   Definitions and structural lemmas for Hodge Tate Datum Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/AlgebraStatements/HodgeTateDatumStatement.lean

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_ac.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_LePreimageOfNil
import Definitions.hex_42.hex_3f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsFinFlatSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.GR
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up
open scoped Matrix
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
def HodgeTateDatumStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 →
    IsAdicComplete (Ideal.span {(p : R)}) R →
  ∀ [Algebra ℤ_[p] R] (P : Out.PolAV (Spec (CommRingCat.of R))),
    Nonempty (TorsRep P.A p) ∧
    ∃ (cp : R) (_ : HodgeTateSetting p v R ℤ_[p] AlgEquiv.refl cp)
      (H : HodgeTateDatum p P.g v R ℤ_[p] AlgEquiv.refl cp) (pt : Nb p P.g → (sp (R₀ := R) R ⟶ P.A)),
      IsTorsPts P.A p pt ∧ ∀ T : TorsRep P.A p, H.AA.carrier = torsFun C T pt
end GlobalTheory.CompanionTheory.Ar.GR


