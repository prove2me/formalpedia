-- Prove2me | Definitions.hex_db.hex_90.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BuiltCols
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_BuiltCols
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T08:31:03.532161+00:00
-- url     : https://prove2.me/theorems/db906cd7-dd34-5141-82df-a1e32cce52fe
-- title:
--   Built Cols
-- statement:
--   Definitions and structural lemmas for Built Cols, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/BuiltCols.lean

import Mathlib
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_6f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CevInjective
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_a3.hex_66.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HtPsiLeIffExists
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_97.hex_0b.Thm_GlobalTheory_GalTheta_Period_period
import Theorems.hex_55.hex_3c.Thm_GlobalTheory_Mem_FieldsLaws_fields_ok

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Core.Rk
open NumberField Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2
def BuiltCols (D : D7) : Prop :=
  ∃ (B : Base) (X : PreX B.toPre) (I : TC B X) (l : I.Laws) (Z : TC.Later B (I.cols l)),
    I.Ok ∧ TC.Pins B X ∧ I.IsTw ∧ ColIn.JetsIn I ∧ D = I.rec7 l Z
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
abbrev MtTrue : HLat B.LL :=
  MtildeH (Pr := B.primes X) B.wts I.Ch (GlobalTheory.Mem.FieldsLaws.fields_ok B) I.sel (I.tup I.mu0) I.Ps
variable (l : I.Laws) (u : B.Word)
def IsRowEmb (j : (MtTrue I).V →ₛₗ[B.embLL] (I.per l u I.mu0).Mt) : Prop :=
  ∀ (z : (MtTrue I).V) (p : (I.stX I.mu0).D ()),
    (j z).1 () p = MvPolynomial.map B.embLL (z.1 (toRow I.sel (I.tup I.mu0) p.1.1)).1
def IsPerTrue (j : (MtTrue I).V →ₛₗ[B.embLL] (I.per l u I.mu0).Mt)
    (e : (I.fm l u I.mu0).ptLat.V →ₗ[B.LL] Module.Dual B.LL (MtTrue I).V) : Prop :=
  ∀ x z, B.embLL (e x z) = (I.per l u I.mu0).period ((I.fm l u I.mu0).ptEmb x) (j z)
def AmbIsTrue (Z : TC.Later B (I.cols l)) (Am : AmbForm (I.rec7 l Z) (RowSide.sharp (I.rec7 l Z))) : Prop :=
  ∃ s : (MtTrue I).V ≃ₗ[B.LL] (show HLat B.LL from Mt (I.rec7 l Z) Am).V,
    (∀ z, s z ∈ (show HLat B.LL from Mt (I.rec7 l Z) Am).L ↔ z ∈ (MtTrue I).L) ∧
    (∀ (v : InfinitePlace B.LL) z,
      Formalism.HermitianLatticesTheory.normAt (show HLat B.LL from Mt (I.rec7 l Z) Am).b (show HLat B.LL from Mt (I.rec7 l Z) Am).X v (s z) =
        Formalism.HermitianLatticesTheory.normAt (MtTrue I).b (MtTrue I).X v z) ∧
    ∀ (w : B.Word) (j : (MtTrue I).V →ₛₗ[B.embLL] (I.per l w I.mu0).Mt), IsRowEmb I l w j → ∀ z,
      ((I.rec7 l Z).eMt w).symm (Am.jAmb (I.rec7 l Z).what₂.mu0 (s z)) = j z
end GlobalTheory.Core.Rk
end


