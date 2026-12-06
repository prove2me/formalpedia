-- Prove2me | Definitions.hex_3b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGoodRowHeckeOfOcc
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGoodRowHeckeOfOcc
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:17:31.801734+00:00
-- url     : https://prove2.me/theorems/3bddef07-b03f-5703-b677-e381fc3f4748
-- title:
--   Exists Good Row Hecke Of Occ
-- statement:
--   Definitions and structural lemmas for Exists Good Row Hecke Of Occ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGoodRowHeckeOfOcc.lean

import Mathlib
import Definitions.hex_95.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GoodIdempotentFixesMemGoodTypeSpace
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_bf.hex_f9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_NHkRow
import Definitions.hex_d2.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeScalarOnSphericalVectors
import Definitions.hex_c9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeEqSmulOfIsot
import Definitions.hex_ea.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowTypeHasSphericalHeckeEigensystem
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoordLattice
import Definitions.hex_e8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivisorsAtInvDualLabelAndStabilizerMul
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankWeightComponentEq
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_f7.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelOperatorsAtPrimeOffLevelDatum
import Definitions.hex_68.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesProperties
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.EigRows
section Abstract
variable {K V ι κ : Type*} [Field K] [AddCommGroup V] [Module K V]
end Abstract
section Record
open Formalism.BasicNotions
def OccGood (D : D7) : Prop :=
  ∀ j, 1 ≤ j → j ≤ D.R.m → ∀ σ : D.what₂.FT, D.what₂.isot j σ ≠ ⊥ → D.nd.goodRow σ
end Record
section Real
open IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx
  Formalism.IndefR.RecTie GlobalTheory.Mem.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
  {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
  {R : RealDat D A3.A Ks} {F : Face D A3.A} {X0 : BaseLevelRowSide D}
abbrev levW (R : RealDat D A3.A Ks) (F : Face D A3.A) (i : Fin D.R.m) : Set (GA D (Wc D i)) :=
  levS _ (R.βW i) (R.datWp i (R.levL F false (sg0 D A3.A)))
abbrev chiW (R : RealDat D A3.A Ks) (F : Face D A3.A) (i : Fin D.R.m) : GA D (Wc D i) → ℂ :=
  levChi _ (R.βW i) (R.datWp i (R.levL F false (sg0 D A3.A)))
abbrev goodW (R : RealDat D A3.A Ks) (F : Face D A3.A) (i : Fin D.R.m) :
    Submodule ℂ (Formalism.IndefR.Mult.MMap (R.MW i (sg0 D A3.A))) :=
  Formalism.IndefR.Mult.goodPart R.θ (R.MW i (sg0 D A3.A)) (levW R F i) (chiW R F i) (R.eWf i (sg0 D A3.A))
def partR (Y : Read (A3 := A3) R F X0) (i : Fin D.R.m) (σ : D.what₂.FT) :
    Submodule ℂ (Formalism.IndefR.Mult.MMap (R.MW i (sg0 D A3.A))) :=
  principalLevelFrame.isotL R.θ (Y.PW i) (R.MW i (sg0 D A3.A)) (levW R F i) (chiW R F i) (R.eWf i (sg0 D A3.A))
    (principalLevelFrame.rowRepR R.θ (Y.eFT σ))
def readW (Y : Read (A3 := A3) R F X0) (i : Fin D.R.m) :
    D.what₂.Mj ((i : ℕ) + 1) →ₗ[ℂ] Formalism.IndefR.Mult.MMap (R.MW i (sg0 D A3.A)) :=
  (R.HW i (sg0 D A3.A)).e ∘ₗ Y.mj.eW i
abbrev SbR (Y : Read (A3 := A3) R F X0) : Finset (HeightOneSpectrum (NumberField.RingOfIntegers D.host.F)) :=
  SsetF R (Y.tupT D.what₂.mu0)
def HkOnParts (Y : Read (A3 := A3) R F X0)
    (lam : Fin D.R.m → D.what₂.FT → HeightOneSpectrum (NumberField.RingOfIntegers D.host.E) → ℕ → ℂ) : Prop :=
  ∀ i σ, partR Y i σ ≤ Formalism.IndefR.Mult.part R.θ (R.MW i (sg0 D A3.A)) (levW R F i) (chiW R F i) (SbR Y) (lam i σ)
end Real
section RealMain
open IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx
  Formalism.IndefR.RecTie GlobalTheory.Mem.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
  {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
  {R : RealDat D A3.A Ks} {F : Face D A3.A} {X0 : BaseLevelRowSide D}
end RealMain
section Spherical
open scoped TensorProduct
open IsDedekindDomain NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Mult
open GlobalTheory.Hk3 (SphOp hyp)
open GlobalTheory.StdFrame (StdPsi)
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
variable {D : D7} {V : HSp D} {n : ℕ}
def IsSphVec (Q : principalLevelFrame.RowPsi V n) (π : Formalism.L2.NG.FinTyp D.host.E n) (P : HeightOneSpectrum (𝓞 D.host.E))
    (x : Formalism.AUTREP.GAf D.host.E n → ℂ) : Prop :=
  x ∈ π.S ∧ ∀ κ, Q.ψ κ ∈ hyp V P → Formalism.L2.NG.rt D.host.E n κ x = x
def ActsOnSph (Q : principalLevelFrame.RowPsi V n) (π : Formalism.L2.NG.FinTyp D.host.E n) (P : HeightOneSpectrum (𝓞 D.host.E)) (d : List ℤ)
    (a : ℂ) : Prop :=
  ∀ B, SphOp V P d B → ∀ x, IsSphVec Q π P x → principalLevelFrame.Hecke₃ Q B x = a • x
open Classical in

def sphEig (Q : principalLevelFrame.RowPsi V n) (π : Formalism.L2.NG.FinTyp D.host.E n) (P : HeightOneSpectrum (𝓞 D.host.E)) (d : List ℤ) : ℂ :=
  if h : ∃ a, ActsOnSph Q π P d a then h.choose else 0
variable {Sp : D.what₂.Tau → SPar} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {M : DSModel V Sp}
  {J : Set (GA D V)} {χ : GA D V → ℂ} {Sb : Finset (HeightOneSpectrum (𝓞 D.host.F))}
def diagLab (n k : ℕ) : List ℤ := List.replicate k 1 ++ List.replicate (n - k) 0
example : diagLab 3 1 = [1, 0, 0] := rfl
variable (V) in

def IsDiagOpAt (J : Set (GA D V)) (χ : GA D V → ℂ) (S : Finset (HeightOneSpectrum (𝓞 D.host.F)))
    (P : HeightOneSpectrum (𝓞 D.host.E)) (k : ℕ) (B : Finset (GA D V)) : Prop :=
  ∃ (e : AE D) (ϖ : 𝓞 D.host.E) (α : GA D V),
    OffS D S P ∧ Formalism.L2.NTheta.IsIdemAt e P ∧ ϖ ∈ P.asIdeal ∧ ϖ ∉ P.asIdeal ^ 2 ∧ k ≤ V.rank ∧
    (∀ g, SuppAt e V g → (g ∈ J ↔ g ∈ KsphC V ∅)) ∧ (∀ g ∈ J, SuppAt e V g → χ g = 1) ∧
    Formalism.L2.NTheta.IsHeckeElt V e (ϖ : D.host.E) k α ∧ (∀ γ ∈ B, SuppAt e V γ) ∧
    IsCosetRep V (locPart V J e) α B
end Spherical
section RealHecke
open IsDedekindDomain NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx
  Formalism.IndefR.RecTie GlobalTheory.Mem.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
  {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
  {R : RealDat D A3.A Ks} {F : Face D A3.A} {X0 : BaseLevelRowSide D}
def typeR (Y : Read (A3 := A3) R F X0) (σ : D.what₂.FT) : Formalism.L2.NG.FinTyp D.host.E D.R.r :=
  principalLevelFrame.rowRepR R.θ (Y.eFT σ)
def rowEig (Y : Read (A3 := A3) R F X0) (i : Fin D.R.m) (σ : D.what₂.FT) (P : HeightOneSpectrum (𝓞 D.host.E)) (d : List ℤ) : ℂ :=
  sphEig (Y.PW i) (typeR Y σ) P d
abbrev levTriv (R : RealDat D A3.A Ks) (i : Fin D.R.m) : Subgroup (GA D (Wc D i)) :=
  levG (Wc D i) (R.βW i) (R.datWp i R.triv)
end RealHecke
end GlobalTheory.EigRows


