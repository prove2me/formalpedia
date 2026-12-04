-- Prove2me | Definitions.hex_fd.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsVecOfNe
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsVecOfNe
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T23:44:48.887264+00:00
-- url     : https://prove2.me/theorems/fd3e8641-c760-5587-970b-e1c03a3aec4e
-- title:
--   Exists Vec Of Ne
-- statement:
--   Definitions and structural lemmas for Exists Vec Of Ne, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsVecOfNe.lean

import Mathlib
import Definitions.hex_dc.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodProjectorSmallestSpaceForms
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
namespace GlobalTheory.KapRedII
section Defs
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
def StepLevAt (R : RealDat D A Ks) (F : Face D A) (b : Bool) (t : T) : Prop :=
  ∀ (k : ℕ), k + 1 < D.R.m → ∀ y : R.CC t (k + 1),
    y.1 ∈ MultT R.θ (R.MY (k + 1)) (levS _ (R.βY (k + 1)) (R.datYt t (k + 1) (R.levR F b)))
        (levChi _ (R.βY (k + 1)) (R.datYt t (k + 1) (R.levR F b))) →
      (R.ioY t k y).1 ∈ MultT R.θ (R.MY k) (levS _ (R.βY k) (R.datYt t k (R.levR F b)))
        (levChi _ (R.βY k) (R.datYt t k (R.levR F b)))
def TopLevAt (R : RealDat D A Ks) (F : Face D A) (b : Bool) (t : T) : Prop :=
  ∀ (y : LinearMap.range (R.cX.toMap R.prX ∘ₗ (R.HX t).e)),
    y.1 ∈ MultT R.θ R.MX (levS _ R.βX (datXP R t (R.levR F b))) (levChi _ R.βX (datXP R t (R.levR F b))) →
      (R.ioX t y).1 ∈ MultT R.θ (R.MY (D.R.m - 1)) (levS _ (R.βY (D.R.m - 1)) (R.datYt t (D.R.m - 1) (R.levR F b)))
        (levChi _ (R.βY (D.R.m - 1)) (R.datYt t (D.R.m - 1) (R.levR F b)))
def RowProjAt (R : RealDat D A Ks) (F : Face D A) (b : Bool) (t : T) : Prop :=
  ∀ (w : MMap (R.MY 0)),
    w ∈ Mult R.θ (R.MY 0) (levS _ (R.βY 0) (R.datYt t 0 (R.levR F b))) (levChi _ (R.βY 0) (R.datYt t 0 (R.levR F b))) →
      postOn (R.MY 0) R.e0 w ∈ goodPart R.θ (R.MY 0) (levS _ (R.βY 0) (R.dat0 (R.levR F b)))
          (levChi _ (R.βY 0) (R.dat0 (R.levR F b))) R.e0 ∧
        ∀ c ∈ goodPart R.θ (R.MY 0) (levS _ (R.βY 0) (R.dat0 (R.levR F b))) (levChi _ (R.βY 0) (R.dat0 (R.levR F b))) R.e0,
          ipM (R.MY 0) (ENNReal.ofReal (RealDat.nP F b)⁻¹ • R.ν0) R.fd0 c w =
            ipM (R.MY 0) (ENNReal.ofReal (RealDat.nP F b)⁻¹ • R.ν0) R.fd0 c (postOn (R.MY 0) R.e0 w)
def TopAdjAt (R : RealDat D A Ks) (F : Face D A) (b : Bool) (t : T) : Prop :=
  ∀ y : R.HE.H, R.HE.e y ∈ R.EEat (R.levR F b) →
    R.cX.toMap R.prX ((R.HX t).e (LinearMap.adjoint (R.Th t) y)) ∈
      MultT R.θ R.MX (levS _ R.βX (datXP R t (R.levR F b))) (levChi _ R.βX (datXP R t (R.levR F b)))
end Defs
section Schur
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
end Schur
end GlobalTheory.KapRedII


