-- Prove2me | Definitions.hex_14.hex_c9.Def_Formalism_SharpRestriction_Divisibility_GoodPartEigenspaceKernelSplitting
-- name    : Formalism_SharpRestriction_Divisibility_GoodPartEigenspaceKernelSplitting
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T08:54:41.579603+00:00
-- url     : https://prove2.me/theorems/14c9f857-29b1-4c76-8747-5d3642aea49f
-- title:
--   Good Part Eigenspace Kernel Splitting
-- statement:
--   Definitions and structural lemmas for Good Part Eigenspace Kernel Splitting, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GoodPartEigenspaceKernelSplitting.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.PGAL
open Formalism.BasicNotions NumberField
section BaseChange
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Classical in

def frS (A : HLat K) (s : K →+* ℂ) : Matrix A.ι A.ι ℂ :=
  if (InfinitePlace.mk s).embedding = s then A.X (InfinitePlace.mk s)
  else (A.X (InfinitePlace.mk s)).map (starRingEnd ℂ)
def ptS (A : HLat K) (s : K →+* ℂ) (x : A.V) : EuclideanSpace ℂ A.ι :=
  (WithLp.equiv 2 (A.ι → ℂ)).symm (Matrix.mulVec (frS A s)⁻¹ (fun i => s (A.b.repr x i)))
def spS (A : HLat K) (s : K →+* ℂ) (U : Submodule K A.V) : Submodule ℂ (EuclideanSpace ℂ A.ι) :=
  Submodule.span ℂ (ptS A s '' (U : Set A.V))
def mapS (A B : HLat K) (s : K →+* ℂ) (φ : A.V →ₗ[K] B.V) :
    EuclideanSpace ℂ A.ι →ₗ[ℂ] EuclideanSpace ℂ B.ι :=
  Matrix.toEuclideanLin ((frS B s)⁻¹ * (LinearMap.toMatrix A.b B.b φ).map s * frS A s)
end BaseChange
structure Loc (D : D7) (Z : DivX D) where

  MtjH : ℕ → HLat D.what₂.LL
  MtjH_good : ∀ j, (MtjH j).Good

  jT : ∀ j, (MtjH j).V ≃ₗ[D.what₂.LL] D.what₂.MtL D.what₂.mu0 j

  jT_lat : ∀ j x, x ∈ (MtjH j).L ↔ ∃ c : D.what₂.Mt D.what₂.mu0 j → 𝓞 D.what₂.LL,
    D.what₂.jMt D.what₂.mu0 j (jT j x) =
      ∑ v ∈ (D.what₂.MtLat D.what₂.mu0 j).gen, D.what₂.embLL ((c v : 𝓞 D.what₂.LL) : D.what₂.LL) • v

  jT_norm : ∀ j x, Formalism.HermitianLatticesTheory.normAt (MtjH j).b (MtjH j).X (InfinitePlace.mk D.what₂.embLL) x =
    ‖D.what₂.jMt D.what₂.mu0 j (jT j x)‖

  TT : Type
  hk : ∀ j, TT → Module.End D.what₂.LL (MtjH j).V
  hk_comm : ∀ j t t', Commute (hk j t) (hk j t')
  hkAd : TT → TT

  ix : EigIdx D Z
section Objects
variable (D : D7) (Z : DivX D) (Y : Loc D Z)
open Classical in

def thL (j : ℕ) : (Y.MtjH j).V →ₗ[D.what₂.LL] (Z.MjH j).V :=
  if h : ∀ x : D.what₂.MtL D.what₂.mu0 j, ∃ y, Z.jM j y = D.what₂.thetaP D.what₂.mu0 j (D.what₂.jMt D.what₂.mu0 j x) then
    (Idx.thetaL Z D.what₂.mu0 j h) ∘ₗ (Y.jT j).toLinearMap
  else 0
def jC (j : ℕ) : (Y.MtjH j).V →ₛₗ[D.what₂.embLL] D.what₂.Mt D.what₂.mu0 j :=
  (D.what₂.jMt D.what₂.mu0 j).comp (Y.jT j).toLinearMap
def MjPart (j : ℕ) (π : D.what₂.FT) : Submodule D.what₂.LL (Z.MjH j).V := (DV.sum₃ Y.ix j (Y.ix.cOf π)).comap (Z.jM j)
def goodPartRationalPoints (j : ℕ) : Submodule D.what₂.LL (Y.MtjH j).V := (LinearMap.range (D.what₂.eMt D.what₂.mu0 j)).comap (jC D Z Y j)
def ZjL (j : ℕ) : Submodule D.what₂.LL (Y.MtjH j).V := (Idx.Z0 D D.what₂.mu0 j).comap (jC D Z Y j)
def KerL (j : ℕ) : Submodule D.what₂.LL (Y.MtjH j).V := LinearMap.ker (thL D Z Y j) ⊓ goodPartRationalPoints D Z Y j
def ZjPart (j : ℕ) (π : D.what₂.FT) : Submodule D.what₂.LL (Y.MtjH j).V :=
  ZjL D Z Y j ⊓ (MjPart D Z Y j π).comap (thL D Z Y j)
def thS (j : ℕ) (s : D.what₂.LL →+* ℂ) :
    EuclideanSpace ℂ (Y.MtjH j).ι →ₗ[ℂ] EuclideanSpace ℂ (Z.MjH j).ι :=
  mapS (Y.MtjH j) (Z.MjH j) s (thL D Z Y j)
def IsLamS (j : ℕ) (π : D.what₂.FT) (s : D.what₂.LL →+* ℂ) (c : ℝ) : Prop :=
  ∀ y ∈ spS (Z.MjH j) s (MjPart D Z Y j π), thS D Z Y j s (LinearMap.adjoint (thS D Z Y j s) y) = (c : ℂ) • y
def LogLamDef : Prop :=
  ∀ j, 1 ≤ j → j ≤ D.R.m → ∀ π, MjPart D Z Y j π ≠ ⊥ → ∀ s c, IsLamS D Z Y j π s c → Z.logLam j π s = Real.log c
end Objects
def SameK (D : D7) (s : D.what₂.LL →+* ℂ) : Prop :=
  ∃ g : D.R.Psi, s.comp D.embE = D.host.emb (g : D.R.GG)
structure CjDat (D : D7) (s : D.what₂.LL →+* ℂ) where

  ga : Equiv.Perm D.what₂.Tau
  ga_def : ∀ τ, (s.comp D.embE).comp
      ((D.host.sigmaOf ((D.eTau τ : D.R.Psi) : D.R.GG) : D.host.E ≃ₐ[ℚ] D.host.E) : D.host.E →+* D.host.E) =
    D.host.emb ((D.eTau (ga τ) : D.R.Psi) : D.R.GG)

  MtC : ℕ → Type
  [iMt : ∀ j, NormedAddCommGroup (MtC j)]
  [iMti : ∀ j, InnerProductSpace ℂ (MtC j)]
  [iMtf : ∀ j, FiniteDimensional ℂ (MtC j)]

  MjC : ℕ → Type
  [iMj : ∀ j, NormedAddCommGroup (MjC j)]
  [iMji : ∀ j, InnerProductSpace ℂ (MjC j)]
  [iMjf : ∀ j, FiniteDimensional ℂ (MjC j)]

  thC : ∀ j, MtC j →ₗ[ℂ] MjC j

  eC : ∀ j, MtC j →ₗ[ℂ] MtC j
  eC_idem : ∀ j, eC j ∘ₗ eC j = eC j
  eC_sa : ∀ j, (eC j).IsSymmetric

  isotC : ∀ j, D.what₂.FT → Submodule ℂ (MjC j)
attribute [instance] CjDat.iMt CjDat.iMti CjDat.iMtf CjDat.iMj CjDat.iMji CjDat.iMjf
abbrev CjFam (D : D7) : Type 1 := ∀ s : D.what₂.LL →+* ℂ, SameK D s → CjDat D s
def sumHkC (D : D7) {s : D.what₂.LL →+* ℂ} (c : CjDat D s) (j : ℕ) : ℝ :=
  ∑ ρ, (InnerProductFormulaField.logHk (D.R.sigW j).1 (DV.aPlus D j (c.ga.symm ρ)) +
    InnerProductFormulaField.logHk (D.R.sigW j).2 (fun i => DV.aMinus D j (c.ga.symm ρ) ((D.R.sigW j).2 - 1 - i)))
section Statements
variable (D : D7) (L : SizeData₂ D) (Z : DivX D) (Y : Loc D Z) (Cj : CjFam D)
def kernelIdempotentPoints (j : ℕ) : Submodule D.what₂.LL (Y.MtjH j).V := (LinearMap.ker (D.what₂.eMt D.what₂.mu0 j)).comap (jC D Z Y j)
def eig (j : ℕ) (c : Y.TT → D.what₂.LL) : Submodule D.what₂.LL (Y.MtjH j).V :=
  ⨅ t, LinearMap.ker (Y.hk j t - c t • (1 : Module.End D.what₂.LL (Y.MtjH j).V))
def ThetaRationalityOverField : Prop :=
  ∀ j, 1 ≤ j → j ≤ D.R.m →
    (∀ x : D.what₂.MtL D.what₂.mu0 j, ∃ y, Z.jM j y = D.what₂.thetaP D.what₂.mu0 j (D.what₂.jMt D.what₂.mu0 j x)) ∧
    (∀ π, Submodule.span ℂ (Z.jM j '' (MjPart D Z Y j π : Set (Z.MjH j).V)) = DV.sum₃ Y.ix j (Y.ix.cOf π)) ∧
    goodPartRationalPoints D Z Y j ⊔ kernelIdempotentPoints D Z Y j = ⊤ ∧
    Submodule.span ℂ (jC D Z Y j '' (ZjL D Z Y j : Set (Y.MtjH j).V)) = Idx.Z0 D D.what₂.mu0 j
def EmbeddingAgreesOnSubfieldUpToConjugation : Prop :=
  ∀ s : D.what₂.LL →+* ℂ, SameK D s ∨ SameK D (ComplexEmbedding.conjugate s)
def ConjugateDatumSingularValueBound (C : ℝ) : Prop :=
  ∀ s (h : SameK D s) j, 1 ≤ j → j ≤ D.R.m → ∀ π, (Cj s h).isotC j π ≠ ⊥ →
    ∃ lam : ℝ, 0 < lam ∧
      (∀ x ∈ (Cj s h).isotC j π,
        (Cj s h).thC j (LinearMap.adjoint ((Cj s h).thC j) x) = (lam : ℂ) • x) ∧
      |Real.log lam - sumHkC D (Cj s h) j| ≤ C * D.R.f * (D.R.nV : ℝ) ^ 2 * InnerProductFormulaField.Lp D L
def RealPlaceHeightSumNonneg : Prop := ∀ j, 1 ≤ j → j ≤ D.R.m → 0 ≤ InnerProductFormulaField.sumHkM D j
def ThetaKillsComplementOfGoodPart : Prop :=
  ∀ j, 1 ≤ j → j ≤ D.R.m →
    D.what₂.thetaP D.what₂.mu0 j ∘ₗ D.what₂.eMt D.what₂.mu0 j = D.what₂.thetaP D.what₂.mu0 j
def DoubleCosetAdjoint' : Prop :=
  ∀ j, 1 ≤ j → j ≤ D.R.m → ∀ (s : D.what₂.LL →+* ℂ) t,
    LinearMap.adjoint (mapS (Y.MtjH j) (Y.MtjH j) s (Y.hk j t)) = mapS (Y.MtjH j) (Y.MtjH j) s (Y.hk j (Y.hkAd t))
def GoodPartEigenspaceKernelSplitting : Prop :=
  ∀ j, 1 ≤ j → j ≤ D.R.m → ∃ CC : Set (Y.TT → D.what₂.LL),
    ZjL D Z Y j = (⨆ c ∈ CC, goodPartRationalPoints D Z Y j ⊓ eig D Z Y j c) ∧
    KerL D Z Y j = (⨆ c ∈ CCᶜ, goodPartRationalPoints D Z Y j ⊓ eig D Z Y j c) ∧
    goodPartRationalPoints D Z Y j = ⨆ c, goodPartRationalPoints D Z Y j ⊓ eig D Z Y j c
def IsotypicPartsInternalDirectSum : Prop := Rows.IsotInternal D.what₂
def ThetaBijectiveReference : Prop :=
  ∀ j, 1 ≤ j → j ≤ D.R.m →
    Function.Bijective ((D.what₂.thetaP D.what₂.mu0 j).domRestrict (Idx.Z0 D D.what₂.mu0 j))
def admitted (C : ℝ) : Prop :=
  ThetaRationalityOverField D Z Y ∧ EmbeddingAgreesOnSubfieldUpToConjugation D ∧ ConjugateDatumSingularValueBound D L Cj C ∧ RealPlaceHeightSumNonneg D ∧ ThetaKillsComplementOfGoodPart D ∧ DoubleCosetAdjoint' D Z Y ∧ GoodPartEigenspaceKernelSplitting D Z Y ∧ IsotypicPartsInternalDirectSum D ∧ ThetaBijectiveReference D
def EmbeddingIsometryIdentity : Prop :=
  ∀ s (h : SameK D s) j, 1 ≤ j → j ≤ D.R.m →
    ∃ (uT : EuclideanSpace ℂ (Y.MtjH j).ι ≃ₗᵢ[ℂ] (Cj s h).MtC j)
      (uM : EuclideanSpace ℂ (Z.MjH j).ι ≃ₗᵢ[ℂ] (Cj s h).MjC j)
      (Rz : (Cj s h).MjC j ≃ₗᵢ[ℂ] (Cj s h).MjC j) (ka : ℂ),
      ‖ka‖ = 1 ∧
      (∀ π, ((Cj s h).isotC j π).map Rz.toLinearEquiv.toLinearMap = (Cj s h).isotC j π) ∧
      (∀ x, uM (thS D Z Y j s x) = ka • Rz ((Cj s h).thC j (uT x))) ∧
      (∀ π, (spS (Z.MjH j) s (MjPart D Z Y j π)).map uM.toLinearEquiv.toLinearMap = (Cj s h).isotC j π) ∧
      (spS (Y.MtjH j) s (goodPartRationalPoints D Z Y j)).map uT.toLinearEquiv.toLinearMap = LinearMap.range ((Cj s h).eC j) ∧
      (spS (Y.MtjH j) s (kernelIdempotentPoints D Z Y j)).map uT.toLinearEquiv.toLinearMap = LinearMap.ker ((Cj s h).eC j)
def ConjugationNormInvariance : Prop :=
  ∀ j (s : D.what₂.LL →+* ℂ),
    (∀ x, ‖ptS (Z.MjH j) (ComplexEmbedding.conjugate s) x‖ = ‖ptS (Z.MjH j) s x‖) ∧
    (∀ x, ‖ptS (Y.MtjH j) (ComplexEmbedding.conjugate s) x‖ = ‖ptS (Y.MtjH j) s x‖) ∧
    ∀ π c, IsLamS D Z Y j π s c → IsLamS D Z Y j π (ComplexEmbedding.conjugate s) c
def ThetaAdjointPositiveScalar (C : ℝ) : Prop :=
  ∀ (s : D.what₂.LL →+* ℂ) j, 1 ≤ j → j ≤ D.R.m → ∀ π, D.what₂.isot j π ≠ ⊥ →
    ∃ lam : ℝ, 0 < lam ∧ IsLamS D Z Y j π s lam ∧
      |Real.log lam - InnerProductFormulaField.sumHk D j| ≤ C * D.R.f * (D.R.nV : ℝ) ^ 2 * InnerProductFormulaField.Lp D L
def LogEigenvalueDeviation (C : ℝ) : Prop :=
  LogLamDef D Z Y → ∀ j, 1 ≤ j → j ≤ D.R.m → ∀ π, D.what₂.isot j π ≠ ⊥ → ∀ s : D.what₂.LL →+* ℂ,
    |Z.logLam j π s - InnerProductFormulaField.sumHk D j| ≤ C * D.R.f * (D.R.nV : ℝ) ^ 2 * InnerProductFormulaField.Lp D L
def LogEigenvalueLowerBound (C : ℝ) : Prop :=
  LogLamDef D Z Y → ∀ j ∈ SizeData₂.lifts D, ∀ π, D.what₂.isot j π ≠ ⊥ → ∀ s : D.what₂.LL →+* ℂ,
    InnerProductFormulaField.sumHkP D j - C * (D.R.f : ℝ) * (D.R.N D.R.m : ℝ) ^ 2 * L.La ≤ Z.logLam j π s
def LogEigenvaluesConjugateInvariant : Prop :=
  LogLamDef D Z Y → ∀ j, 1 ≤ j → j ≤ D.R.m → ∀ π, D.what₂.isot j π ≠ ⊥ → ∀ s : D.what₂.LL →+* ℂ,
    Z.logLam j π (ComplexEmbedding.conjugate s) = Z.logLam j π s
def ConclusionE : Prop :=
  ∀ (s : D.what₂.LL →+* ℂ) j, 1 ≤ j → j ≤ D.R.m →
    (∀ x ∈ spS (Y.MtjH j) s (goodPartRationalPoints D Z Y j), ∀ y ∈ spS (Y.MtjH j) s (kernelIdempotentPoints D Z Y j), inner ℂ x y = 0) ∧
    spS (Y.MtjH j) s (ZjL D Z Y j) = (LinearMap.ker (thS D Z Y j s))ᗮ ⊓ spS (Y.MtjH j) s (goodPartRationalPoints D Z Y j) ∧
    spS (Y.MtjH j) s (ZjL D Z Y j) = LinearMap.range (LinearMap.adjoint (thS D Z Y j s ∘ₗ
      ((spS (Y.MtjH j) s (goodPartRationalPoints D Z Y j)).starProjection :
        EuclideanSpace ℂ (Y.MtjH j).ι →ₗ[ℂ] EuclideanSpace ℂ (Y.MtjH j).ι))) ∧
    (∀ π c, IsLamS D Z Y j π s c → ∀ x ∈ spS (Y.MtjH j) s (ZjPart D Z Y j π),
      LinearMap.adjoint (thS D Z Y j s) (thS D Z Y j s x) = (c : ℂ) • x) ∧
    ∀ π, Module.finrank ℂ (spS (Z.MjH j) s (MjPart D Z Y j π)) = Module.finrank ℂ (DV.sum₃ Y.ix j (Y.ix.cOf π)) ∧
      Module.finrank ℂ (spS (Y.MtjH j) s (ZjPart D Z Y j π)) = Module.finrank ℂ (DV.sum₃ Y.ix j (Y.ix.cOf π))
def Stmt (C K : ℝ) : Prop :=
  admitted D L Z Y Cj C → EmbeddingIsometryIdentity D Z Y Cj →
    ConjugationNormInvariance D Z Y ∧ ThetaAdjointPositiveScalar D L Z Y C ∧ LogEigenvalueDeviation D L Z Y C ∧ LogEigenvaluesConjugateInvariant D Z Y ∧ ConclusionE D Z Y ∧
      (0 ≤ C → 0 ≤ InnerProductFormulaField.Lp D L → InnerProductFormulaField.Lp D L ≤ K * L.La → LogEigenvalueLowerBound D L Z Y (C * K))
end Statements
section Rows
variable (D : D7) (Z : DivX D) (E : EigIdx D Z) {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]
  (S : RowSide D EE) (A : AmbForm D S)
structure LocX where
  TX : Type
  hkX : TX → Module.End D.what₂.LL (A.MtH D.what₂.mu0).V
  hkX_comm : ∀ t t', Commute (hkX t) (hkX t')

  hkXAd : TX → TX

  cs : E.Pi → TX → D.what₂.LL
def V0X : Submodule D.what₂.LL (A.MtH D.what₂.mu0).V := (S.V0 D.what₂.mu0).comap (A.jAmb D.what₂.mu0)
def UX : Submodule D.what₂.LL (A.MtH D.what₂.mu0).V := (S.Usp D.what₂.mu0).comap (A.jAmb D.what₂.mu0)
def QX (pt : Submodule ℂ EE) : Submodule D.what₂.LL (A.MtH D.what₂.mu0).V :=
  V0X D S A ⊓ (pt.comap (S.iota D.what₂.mu0)).comap (A.jAmb D.what₂.mu0)
def qnS (v : InfinitePlace D.what₂.LL) (q : (A.MtH D.what₂.mu0).V) : ℝ :=
  ⨅ u : UX D S A, Formalism.HermitianLatticesTheory.normAt (A.MtH D.what₂.mu0).b (A.MtH D.what₂.mu0).X v (q + (u : (A.MtH D.what₂.mu0).V))
def EEMetricDef (pt : E.Pi → Submodule ℂ EE) : Prop :=
  ∀ s : D.what₂.LL →+* ℂ, InfinitePlace.mk s ≠ InfinitePlace.mk D.what₂.embLL →
    ∀ (x : E.Pi → S.RR.V) (q : E.Pi → (A.MtH D.what₂.mu0).V),
      (∀ c, q c ∈ QX D S A (pt c) ∧ S.jEE (x c) = S.iota D.what₂.mu0 (A.jAmb D.what₂.mu0 (q c))) →
      Formalism.HermitianLatticesTheory.normAt S.RR.b S.RR.X (InfinitePlace.mk s) (∑ c, x c) ^ 2 =
        ∑ c, Z.kapR s * Real.exp (∑ j ∈ SizeData₂.lifts D, DV.logLamC E j c s) * qnS D S A (InfinitePlace.mk s) (q c) ^ 2
def KapConj : Prop := ∀ s : D.what₂.LL →+* ℂ, Z.kapR (ComplexEmbedding.conjugate s) = Z.kapR s
variable {D Z E S A} in

def LocX.eig (W : LocX D Z E S A) (c : W.TX → D.what₂.LL) : Submodule D.what₂.LL (A.MtH D.what₂.mu0).V :=
  ⨅ t, LinearMap.ker (W.hkX t - c t • (1 : Module.End D.what₂.LL (A.MtH D.what₂.mu0).V))
def HeckeAdjointIsHeckeOperator (W : LocX D Z E S A) : Prop :=
  ∀ (s : D.what₂.LL →+* ℂ) t,
    LinearMap.adjoint (mapS (A.MtH D.what₂.mu0) (A.MtH D.what₂.mu0) s (W.hkX t)) =
      mapS (A.MtH D.what₂.mu0) (A.MtH D.what₂.mu0) s (W.hkX (W.hkXAd t))
def PartsStableDistinct (W : LocX D Z E S A) (pt : E.Pi → Submodule ℂ EE) : Prop :=
  (∀ t, (V0X D S A).map (W.hkX t) ≤ V0X D S A ∧ (UX D S A).map (W.hkX t) ≤ UX D S A) ∧
  Function.Injective W.cs ∧
    ∀ c, QX D S A (pt c) = UX D S A ⊔ (V0X D S A ⊓ W.eig (W.cs c))
def GoodPartSumOfIsotypicParts (pt : E.Pi → Submodule ℂ EE) : Prop := V0X D S A = ⨆ c, QX D S A (pt c)
def EigenpartsOrthogonal (pt : E.Pi → Submodule ℂ EE) : Prop :=
  ∀ (v : InfinitePlace D.what₂.LL) (q : E.Pi → (A.MtH D.what₂.mu0).V), (∀ c, q c ∈ QX D S A (pt c)) →
    qnS D S A v (∑ c, q c) ^ 2 = ∑ c, qnS D S A v (q c) ^ 2
def IsotypicPartsOrthogonality (W : LocX D Z E S A) (pt : E.Pi → Submodule ℂ EE) : Prop :=
  HeckeAdjointIsHeckeOperator D Z E S A W → PartsStableDistinct D Z E S A W pt → EigenpartsOrthogonal D Z E S A pt
end Rows
section DecRows
variable (D : D7) (Z : DivX D) (E : EigIdx D Z) (A : AmbForm D (RowSide.sharp D)) (W : LocX D Z E (RowSide.sharp D) A)
def GoodPartSumOfEigenspaces : Prop :=
  V0X D (RowSide.sharp D) A = ⨆ c : W.TX → D.what₂.LL, V0X D (RowSide.sharp D) A ⊓ W.eig c
def EigenpartZeroOffIndex : Prop :=
  ∀ c : W.TX → D.what₂.LL, (∀ σ : Fin D.what₂.Drows, c ≠ W.cs (DV.ftP E σ)) →
    V0X D (RowSide.sharp D) A ⊓ W.eig c ≤ UX D (RowSide.sharp D) A
def IotaPreservesRationalPoints : Prop :=
  ∀ q, q ∈ V0X D (RowSide.sharp D) A → ∃ x : D.div.RR.V, D.jEE x = D.what₂.iota D.what₂.mu0 (A.jAmb D.what₂.mu0 q)
def GoodPartEigenspaceDecomposition : Prop :=
  V0X D (RowSide.sharp D) A = UX D (RowSide.sharp D) A ⊔
    ⨆ σ : Fin D.what₂.Drows, V0X D (RowSide.sharp D) A ⊓ W.eig (W.cs (DV.ftP E σ))
def GoodPartDecompositionOverField : Prop :=
  UX D (RowSide.sharp D) A = ⨆ c : W.TX → D.what₂.LL, UX D (RowSide.sharp D) A ⊓ W.eig c
def RationalIsotypicDecomposition : Prop :=
  0 < D.what₂.Drows →
  ∀ (x : D.div.RR.V) (q : (A.MtH D.what₂.mu0).V), A.jAmb D.what₂.mu0 q ∈ D.what₂.V0 D.what₂.mu0 →
    D.jEE x = D.what₂.iota D.what₂.mu0 (A.jAmb D.what₂.mu0 q) →
    ∃ (xs : E.Pi → (RowSide.sharp D).RR.V) (qs : E.Pi → (A.MtH D.what₂.mu0).V),
      (∀ c, qs c ∈ QX D (RowSide.sharp D) A (DV.EEcpart D E c) ∧
        (RowSide.sharp D).jEE (xs c) = (RowSide.sharp D).iota D.what₂.mu0 (A.jAmb D.what₂.mu0 (qs c))) ∧
      (∑ c, xs c) = x ∧ (∑ c, qs c) = q ∧
      ∀ c, (∀ σ, DV.ftP E σ ≠ c) → ∀ v, qnS D (RowSide.sharp D) A v (qs c) = 0
def AdmDec : Prop :=
  HeckeAdjointIsHeckeOperator D Z E (RowSide.sharp D) A W ∧ GoodPartSumOfEigenspaces D Z E A W ∧ PartsStableDistinct D Z E (RowSide.sharp D) A W (DV.EEcpart D E) ∧
    EigenpartZeroOffIndex D Z E A W ∧ IotaPreservesRationalPoints D A
def ConditionalGoodPartDecomposition : Prop := AdmDec D Z E A W → GoodPartEigenspaceDecomposition D Z E A W ∧ GoodPartDecompositionOverField D Z E A W ∧ RationalIsotypicDecomposition D Z E A
end DecRows
section Family
variable {eps : ℝ}
def KudlaFamilyStatement (C K : ℝ) (Fm : Formalism.MainNotions.FamP eps) (_CH : ℝ) (YF : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, Loc (Fm.D x i) (Fm.X x i))
    (CjF : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, CjFam (Fm.D x i)) : Prop :=
  ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Stmt (Fm.D x i) (Fm.L x i) (Fm.X x i) (YF x hx i) (CjF x hx i) C K
def FamilyEigenDecompositionAtLevel (Fm : Formalism.MainNotions.FamP eps) (_CH : ℝ)
    (EF : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, EigIdx (Fm.D x i) (Fm.X x i))
    (AF : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, AmbForm (Fm.D x i) (RowSide.sharp (Fm.D x i)))
    (WF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), LocX (Fm.D x i) (Fm.X x i) (EF x hx i) (RowSide.sharp (Fm.D x i)) (AF x hx i)) : Prop :=
  ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), IsotypicPartsOrthogonality (Fm.D x i) (Fm.X x i) (EF x hx i) (RowSide.sharp (Fm.D x i)) (AF x hx i) (WF x hx i)
    (DV.EEcpart (Fm.D x i) (EF x hx i))
def FamilyGoodPartDecomposition (Fm : Formalism.MainNotions.FamP eps) (_CH : ℝ)
    (EF : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, EigIdx (Fm.D x i) (Fm.X x i))
    (AF : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, AmbForm (Fm.D x i) (RowSide.sharp (Fm.D x i)))
    (WF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), LocX (Fm.D x i) (Fm.X x i) (EF x hx i) (RowSide.sharp (Fm.D x i)) (AF x hx i)) : Prop :=
  ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), ConditionalGoodPartDecomposition (Fm.D x i) (Fm.X x i) (EF x hx i) (AF x hx i) (WF x hx i)
end Family
abbrev ObjClass : Type 1 := ∀ {D : D7} {Z : DivX D}, Loc D Z → CjFam D → Prop
abbrev OpClass : Type 1 := ∀ {D : D7} {Z : DivX D} {E : EigIdx D Z} {A : AmbForm D (RowSide.sharp D)}, LocX D Z E (RowSide.sharp D) A → Prop
def ClosedAbsoluteShare (𝒞 : Formalism.MainNotions.FamClass) (𝒪 : ObjClass) (𝒲 : OpClass) : Prop :=
  (∀ C K : ℝ, Formalism.MainNotions.Closed 𝒞 (fun Fm CH => ∀ YF CjF, (∀ x hx i, 𝒪 (YF x hx i) (CjF x hx i)) → KudlaFamilyStatement C K Fm CH YF CjF)) ∧
    Formalism.MainNotions.Closed 𝒞 (fun Fm CH => ∀ EF AF WF, (∀ x hx i, 𝒲 (WF x hx i)) → FamilyEigenDecompositionAtLevel Fm CH EF AF WF ∧ FamilyGoodPartDecomposition Fm CH EF AF WF)
section
variable {K : Type} [Field K] [NumberField K] [StarRing K]
end
section GlueD
variable (D : D7) (L : SizeData₂ D) (Z : DivX D) (Y : Loc D Z) (Cj : CjFam D)
end GlueD
section
variable {K : Type} [Field K] [NumberField K] [StarRing K]
def cj {ι : Type} (v : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i => starRingEnd ℂ (v.ofLp i))
end
section
variable {K : Type} [Field K] [NumberField K] [StarRing K]
end
end Formalism.MainNotions.PGAL
end


