-- Prove2me | Definitions.hex_02.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DegreeEqTotDeg
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DegreeEqTotDeg
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:14:37.255415+00:00
-- url     : https://prove2.me/theorems/027b8220-25fc-506c-86f0-01dc1facd6fd
-- title:
--   Degree Eq Tot Deg
-- statement:
--   Definitions and structural lemmas for Degree Eq Tot Deg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DegreeEqTotDeg.lean

import Mathlib
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_a4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAlgOfFinite
import Definitions.hex_aa.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntMulMemInvHalfDifferent
import Definitions.hex_09.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotMemVGsOfMemQE
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
import Definitions.hex_73.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubConjEqNeg
import Definitions.hex_d7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GmapToAddSubgroup
import Definitions.hex_96.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmulLatMatOf
import Definitions.hex_da.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetIdLatGmap
import Definitions.hex_90.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VacuumEntireAndNormalizedJetsAlgebraicStatement
import Definitions.hex_5c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAlgJetSet
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormalisedFamilySatisfiesEquivarianceLawsStatement
import Definitions.hex_dd.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilOThZeroTriv
import Definitions.hex_96.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMovesOfSelfDual
import Definitions.hex_f3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanRangeEmb4EqTop
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalisedFamilyLatticeHypAndSmooth
import Definitions.hex_0d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormEqOfSplit
import Definitions.hex_bb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdDifferent
import Definitions.hex_f2.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeTransportPreservesSelfDual
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_0e.hex_87.Thm_GlobalTheory_Mem_Col2_exists_ambIn_ok

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker
open ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar)
namespace JetEx
@[reducible] def hostFields {R : Ranks} (H : Host R) : Fields where
  F := H.F
  E := H.E
  K := H.E
  starE := H.cmStar
  starK := H.cmStar
  Tau := Tau R
  deTau := Classical.decEq _
  emb τ := (H.sigmaOf (τ : R.GG) : H.E →+* H.E)
def hostAmb {R : Ranks} {H : Host R} (J : AmbIn H) (χ : Submodule (𝓞 H.E) H.E → ℂ) : Amb (hostFields H) where
  σ₀ := H.φ₀
  δ := J.δ
  d := H.d
  sc := (TaylorLogMetric.area (Th.lamOf H ⊤ J.δ))⁻¹
  AA := Th.perAA H ⊤
  cD := J.cD
  e a b N N' := J.V.eNat χ a b N N'
  chiF a b N N' := Th.chiFac H χ a b N N'
open Classical in

@[reducible] def hostWts (P : Pre) : Wts (hostFields P.host) P.Word P.R where
  row := fun τ => RowPar.of (P.hc τ)
  hc := P.hcW
  tops := Finset.univ.filter fun τ : Tau P.R => (τ : P.R.GG) ∈ P.host.topPlaces
def totDeg (P : Pre) (u : P.Word) (i : ℕ) : ℕ := (∑ τ, ∑ r, ((hostWts P).nuW u (i + 1) τ).w r).toNat
def ramSet {R : Ranks} (H : Host R) (ξ : HChar H.E) : Set (HeightOneSpectrum (𝓞 H.F)) :=
  {v | ¬ ∀ a : Ideles H.E, finAf H.F H.E a ∈ inertAt H.E v → ξ.1 a = 1}
def badP (P : Pre) (Ξ : Set (HChar P.host.E)) : Set (HeightOneSpectrum (𝓞 P.host.E)) :=
  (⋃ u, {Q | ((P.T u : ℕ) : 𝓞 P.host.E) ∈ Q.asIdeal}) ∪ (⋃ i, {Q | ((P.host.g i : ℕ) : 𝓞 P.host.E) ∈ Q.asIdeal}) ∪
    ⋃ ξ ∈ {ξ ∈ Ξ | (ramSet P.host ξ).Finite}, ⋃ v ∈ ramSet P.host ξ, {Q | Q.asIdeal.under (𝓞 P.host.F) = v.asIdeal}
variable {B : Base} {X : PreX B.toPre}
section Lat
open Formalism.L2.Th1.H GlobalTheory.ThetaMove GlobalTheory.ThetaMove.SeamMoves
end Lat
def amb0 {R : Ranks} (H : Host R) : AmbIn H := (exists_ambIn_ok H).choose
def stepSet (P : Pre) (χ : HChar P.host.E)
    (k : P.Word × ℕ × Finset (HeightOneSpectrum (𝓞 P.host.E)) × Finset (HeightOneSpectrum (𝓞 P.host.E))) : Set ℂ :=
  jetSet (hostAmb (amb0 P.host) (chiId χ)) (P.R.N k.2.1) (P.R.N (k.2.1 + 1)) k.2.2.1
    ((∏ Q ∈ k.2.2.2, qOf Q) ^ P.R.m * (P.T k.1 * (∏ Q ∈ k.2.2.2, qOf Q) ^ P.R.m)) (totDeg P k.1 k.2.1)
def allSet (P : Pre) (χ : HChar P.host.E) (Ξ : Set (HChar P.host.E)) : Set ℂ :=
  (⋃ k ∈ {k : P.Word × ℕ × Finset (HeightOneSpectrum (𝓞 P.host.E)) × Finset (HeightOneSpectrum (𝓞 P.host.E)) |
      (k.2.1 < P.R.m ∧ (∀ Q ∈ k.2.2.1, Q ∈ badP P Ξ) ∧ ∀ Q ∈ k.2.2.2, Q ∈ badP P Ξ) ∧ FinAlg (stepSet P χ k)}, stepSet P χ k) ∪
    (fun Q => Complex.exp (2 * Real.pi * Complex.I / ((qOf Q ^ (2 * P.R.m) : ℕ) : ℂ))) '' badP P Ξ
open Classical in

def gens (P : Pre) (χ : HChar P.host.E) (Ξ : Set (HChar P.host.E)) : Finset ℂ :=
  if h : FinAlg (allSet P χ Ξ) then h.choose else ∅
end JetEx
end GlobalTheory.Mem.Col2
end


