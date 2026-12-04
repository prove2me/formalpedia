-- Prove2me | Definitions.hex_57.hex_ef.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DefiniteIndexDimensionCounts
-- name    : Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DefiniteIndexDimensionCounts
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:36:56.600083+00:00
-- url     : https://prove2.me/theorems/57efb9a7-6585-5c15-b3bd-daf72125ac1a
-- title:
--   Definite Index Dimension Counts
-- statement:
--   Definitions and structural lemmas for Definite Index Dimension Counts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/DefiniteIndexDimensionCounts.lean

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
namespace GlobalTheory.IndefiniteRowSideFullHecke.DegreeClassification
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Objects
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A)
def levW (i : Fin D.R.m) (P : LevelP R.Pg D.R.r ℂ) : Subgroup (GL (Fin (Wc D i).rank) (EAf D)) :=
  lev D.sp.cm (Wc D i).gram (R.βW i) (R.datWp i P)
def levK (i : Fin D.R.m) : Subgroup (GL (Fin (Wc D i).rank) (EAf D)) := levW R i R.triv
abbrev Cls (i : Fin D.R.m) : Type := Cl D.sp.cm (Wc D i).gram (levK R i)
def clsOf (i : Fin D.R.m) (x : UA D.sp.cm (Wc D i).gram) : Cls R i := Quotient.mk'' x
def levB (b : Bool) : LevelP R.Pg D.R.r ℂ := R.levL F b (sg0 D A)
def dimRho (i : Fin D.R.m) : ℕ := ∏ ρ, Module.finrank ℂ ((R.MW i (sg0 D A)).H ρ)
def dK (i : Fin D.R.m) : ℕ := Module.finrank ℂ (R.Wall i (sg0 D A))
def allAt (b : Bool) (i : Fin D.R.m) : Submodule ℂ (MMap (R.MW i (sg0 D A))) :=
  Mult R.θ (R.MW i (sg0 D A)) (levS _ (R.βW i) (R.datWp i (levB R F b))) (levChi _ (R.βW i) (R.datWp i (levB R F b)))
def d0 (b : Bool) (i : Fin D.R.m) : ℕ := Module.finrank ℂ (allAt R F b i)
def dGood (b : Bool) (i : Fin D.R.m) : ℕ := Module.finrank ℂ (R.Wat i (sg0 D A) (levB R F b))
def repB (b : Bool) (i : Fin D.R.m) : Representation ℂ (F.lvl b).P (R.HW i (sg0 D A)).H :=
  (R.gW i (sg0 D A)).comp (F.lvl b).P.subtype
def PrincipalCount (i : Fin D.R.m) : Prop :=
  Finite (Cls R i) ∧ Nonempty (Cls R i) ∧ (∀ c : Cls R i, Gam c = ⊥) ∧
    (∀ ρ, FiniteDimensional ℂ ((R.MW i (sg0 D A)).H ρ)) ∧ 1 ≤ dimRho R i ∧
    FiniteDimensional ℂ (R.Wall i (sg0 D A)) ∧ dK R i = Nat.card (Cls R i) * dimRho R i ∧ 1 ≤ dK R i
def ActsFreely (b : Bool) (i : Fin D.R.m) : Prop :=
  (∀ u ∈ (levB R F b).H, ∃ κ ∈ levW R i (levB R F b), rTup (R.βW i) (R.datWp i (levB R F b)) κ = u) ∧
    ∀ x κ : UA D.sp.cm (Wc D i).gram, (κ : GL (Fin (Wc D i).rank) (EAf D)) ∈ levW R i (levB R F b) →
      clsOf R i (x * κ) = clsOf R i x → rTup (R.βW i) (R.datWp i (levB R F b)) (κ : GL (Fin (Wc D i).rank) (EAf D)) = 1
def FreeCount (b : Bool) (i : Fin D.R.m) : Prop :=
  (∃ N : ℕ, Nat.card (F.lvl b).P * N = dK R i ∧
      Nonempty ((repB R F b i).asModule ≃ₗ[MonoidAlgebra ℂ (F.lvl b).P] (Fin N → MonoidAlgebra ℂ (F.lvl b).P))) ∧
    Nat.card (F.lvl b).P * d0 R F b i = dK R i ∧ 1 ≤ d0 R F b i
def GoodShare (δ : ℝ) (b : Bool) (i : Fin D.R.m) : Prop :=
  (1 - δ) * (d0 R F b i : ℝ) ≤ (dGood R F b i : ℝ) ∧ 0 < (1 - δ) * (d0 R F b i : ℝ)
structure HidaSetting : Prop where
  lev : R.toLevCh.Is A.μ0
  grp : R.IsGrp F
  fam : R.IsFam
  models : R.IsModels
  chain : R.IsChain
  thP : R.IsThP
  scal : R.IsScal F
end Objects
def DefiniteFree : Prop :=
  ∀ (D : D7) (L : SizeData₂ D) (_ : ParameterChoice' D L) (G : Type) [Group G] [Fintype G] (Pl0 T : Type)
    (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
    (R : RealDat D A Ks) (F : Face D A), HidaSetting R F → ∀ i : Fin D.R.m, (i : ℕ) + 1 = D.R.m →
    PrincipalCount R i ∧ ∀ b : Bool, ActsFreely R F b i ∧ FreeCount R F b i
def DefiniteGoodShare : Prop :=
  ∀ eps : ℝ, 0 < eps → ∃ x₀ : ℝ, ∀ (D : D7) (L : SizeData₂ D) (_ : ParameterChoice' D L), L.sc.eps = eps → x₀ ≤ L.sc.x →
    Formalism.MainNotions.SizesAt L → GlobalTheory.GLq.ESerTie D →
    ∀ (G : Type) [Group G] [Fintype G] (Pl0 T : Type)
      (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
      (R : RealDat D A Ks) (F : Face D A), HidaSetting R F → ∀ i : Fin D.R.m, (i : ℕ) + 1 = D.R.m →
      ∀ b : Bool, GoodShare R F (Real.exp (-(L.sc.x ^ (L.sc.ez / 7)))) b i
def GoodVectorsDefinite : Prop := DefiniteFree ∧ DefiniteGoodShare
end GlobalTheory.IndefiniteRowSideFullHecke.DegreeClassification
end


