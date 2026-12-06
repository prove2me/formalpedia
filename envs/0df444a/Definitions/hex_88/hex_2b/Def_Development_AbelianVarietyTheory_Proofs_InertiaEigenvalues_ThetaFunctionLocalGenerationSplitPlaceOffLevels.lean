-- Prove2me | Definitions.hex_88.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionLocalGenerationSplitPlaceOffLevels
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionLocalGenerationSplitPlaceOffLevels
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:31:19.114339+00:00
-- url     : https://prove2.me/theorems/882b6078-aed9-5055-ab5d-f17f848f0aeb
-- title:
--   Theta Function Local Generation Split Place Off Levels
-- statement:
--   Definitions and structural lemmas for Theta Function Local Generation Split Place Off Levels, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaFunctionLocalGenerationSplitPlaceOffLevels.lean

import Mathlib
import Definitions.hex_a0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DropPlInsert
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_03.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSameImagesMatrix
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_14.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitFrameSelfDualLatticeCompletion
import Definitions.hex_ba.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLatticeIffIntegralMatrixSplitChart
import Definitions.hex_25.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialIffGIntOfSuppAtSplit
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_52.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FockVectorsChainIsVacuumOffThetaLevels
import Definitions.hex_77.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionLiftPairStepVectorInvLevelChar
import Definitions.hex_68.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeMultipleMemOpenLevel
import Definitions.hex_ec.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeFinitelyGenerated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
noncomputable section
namespace GlobalTheory.DownLift.SplitGen
variable {D : D7}
abbrev lat0 (S T : HSp D) : AddSubgroup (WO S T) := latO S T (L0c D S) (L0c D T) fun _ => True
def InvForm (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (e : AE D) (ℓ : (WO S T → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∀ u : WO S T, IsHalf (cA D e) u → ∀ f, IsThetaFunO ψ S T f → ℓ (heisO ψ S T u f) = ℓ f
def HalfVac (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (e : AE D) (f : WO S T → ℂ) : Prop :=
  IsThetaFunO ψ S T f ∧ ∀ u ∈ lat0 S T, IsHalf e u ∨ IsHalf (cA D e) u → heisO ψ S T u f = f
def locSpan (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (e : AE D) (f : WO S T → ℂ) : Submodule ℂ (WO S T → ℂ) :=
  Submodule.span ℂ {φ | ∃ u : WO S T, IsHalf (e + cA D e) u ∧ φ = heisO ψ S T u f}
variable {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {e : AE D}
section Average
open GlobalTheory.SplitScalar
def invNat (D : D7) (k : ℕ) : AE D := incA D ((k : D.host.E)⁻¹)
def latUp (S T : HSp D) (k : ℕ) : AddSubgroup (WO S T) := (lat0 S T).comap (nsmulAddMonoidHom k)
def latDown (S T : HSp D) (k : ℕ) : AddSubgroup (WO S T) := (lat0 S T).comap (DistribSMul.toAddMonoidHom _ (invNat D k))
end Average
section Generation
open GlobalTheory.SplitScalar
variable {χS χT : (AE D)ˣ →* Circle} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
def vacGen (ψ : AddChar (AF D.host.F) ℂ) (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)) (e : AE D)
    (f : WO S T → ℂ) : Set (WO S T → ℂ) :=
  {F | ∃ (h : GA D T) (φ : WO S T → ℂ), φ ∈ locSpan ψ S T e f ∧ HalfVac ψ S T e φ ∧ F = om (1, h) φ}
end Generation
section Transfer
open GlobalTheory.SplitScalar
variable {χS χT : (AE D)ˣ →* Circle} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
end Transfer
section Real
open GlobalTheory.SplitScalar
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {i : Fin D.R.m} {t : T}
  {Sb : Finset (HeightOneSpectrum (𝓞 D.host.F))} {v : HeightOneSpectrum (𝓞 D.host.F)} {ε : AF D.host.F}
end Real
end GlobalTheory.DownLift.SplitGen
end


