-- Prove2me | Definitions.hex_35.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotInternalOfRead
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotInternalOfRead
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T18:30:31.579741+00:00
-- url     : https://prove2.me/theorems/3567750b-4b4b-54bb-89e6-109fc923a27b
-- title:
--   Isot Internal Of Read
-- statement:
--   Definitions and structural lemmas for Isot Internal Of Read, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsotInternalOfRead.lean

import Mathlib
import Definitions.hex_0d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftThetaMapInnerEqLambdaLabelPartBaseLevel
import Definitions.hex_3e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFamilyLabelContainingFiniteTypeParts
import Definitions.hex_91.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftScalarEqLabelScalar
import Definitions.hex_c8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteTypesViaFullHeckeAlgebraEigensystems
import Definitions.hex_31.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftFormsInternalDirectSumIsotypic
import Definitions.hex_f2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DownLiftUpLiftPositiveScalarUsedTuples
import Definitions.hex_16.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTupleAlt
import Definitions.hex_d7.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLiftLabelEqFinrankFace3
import Definitions.hex_0a.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerThetaRatEqLam
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_98.hex_57.Thm_GlobalTheory_HeckeOrthSum_IsPosOn_iSupIndep
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
open Classical
open GlobalTheory.Mem.R3.HasLabelling
namespace GlobalTheory.Mem.R3.LamMetric.L0
end GlobalTheory.Mem.R3.LamMetric.L0
namespace GlobalTheory.Mem.R3.LabProof.L0
end GlobalTheory.Mem.R3.LabProof.L0
namespace GlobalTheory.Mem.R3.LamLab.L0
end GlobalTheory.Mem.R3.LamLab.L0
namespace GlobalTheory.Mem.R3.L0
open Classical in

def Lam3 {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
    {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat3 D A3 Ks} {F : Face3 D A3} {X0 : BaseLevelRowSide D}
    {Y : Read (A3 := A3) R.toRealDat F.lv2 X0} (Z : GlobalTheory.Mem.R3.Rw.RationalReadingWithoutCongruence R F X0 Y) : Prop :=
  ∃ cOf : D.what₂.FT → A3.fam3.base3.Ix,
    (∀ (i : Fin D.R.m) (c : A3.fam3.base3.Ix),
      iSupIndep (fun σ : {σ : D.what₂.FT // cOf σ = c} => D.what₂.isot ((i : ℕ) + 1) σ.1) ∧
      (⨆ σ : {σ : D.what₂.FT // cOf σ = c}, D.what₂.isot ((i : ℕ) + 1) σ.1) =
        Submodule.span ℂ ((Z.jW i) '' ((s0Of R F).Wp i c : Set (Fin ((s0Of R F).dW i) → D.what₂.LL)))) ∧
    (∀ (i : Fin D.R.m) (t : T) (σ : D.what₂.FT),
      (Y.tup t = D.what₂.mu0 ∨ ∃ w, Y.tup t = D.what₂.muAt w) → D.what₂.isot ((i : ℕ) + 1) σ ≠ ⊥ →
      D.what₂.lamP (Y.tup t) ((i : ℕ) + 1) σ = (s0Of R F).lam i t (cOf σ) A3.fam3.base3.v0) ∧
    (∀ c : A3.fam3.base3.Ix,
      ∑ σ ∈ Finset.univ.filter (fun σ => cOf σ = c), D.what₂.nRows0 σ = Module.finrank D.what₂.LL ((s0Of R F).Ep c))
end GlobalTheory.Mem.R3.L0
namespace GlobalTheory.Mem.R3.L0
end GlobalTheory.Mem.R3.L0
namespace GlobalTheory.IsotSum.L0
end GlobalTheory.IsotSum.L0
namespace GlobalTheory.IsotSum.L0
end GlobalTheory.IsotSum.L0
namespace GlobalTheory.NRows.LamUsedProof.L0
end GlobalTheory.NRows.LamUsedProof.L0
end


