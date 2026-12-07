-- Prove2me | Definitions.hex_3c.hex_8e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsUnitScalingSelfdualHermMeasures
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsUnitScalingSelfdualHermMeasures
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:10:49.673363+00:00
-- url     : https://prove2.me/theorems/3c8ec5fa-6f4e-58c8-8749-0c5a18a67579
-- title:
--   Exists Unit Scaling Selfdual Herm Measures
-- statement:
--   Definitions and structural lemmas for Exists Unit Scaling Selfdual Herm Measures, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ExistsUnitScalingSelfdualHermMeasures.lean

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_55.hex_7f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsUnipotentInvariantCompactlySupportedWeightStatement
import Definitions.hex_9d.hex_d8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SelfdualMeasureTransportEquivStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix Kronecker
noncomputable section
namespace GlobalTheory.CompanionTheory.SW.HermSd
section Alg
variable {F E : Type} [Field F] [Field E] [Algebra F E]
def gramB (σ : E →ₐ[F] E) {d : ℕ} (b : Module.Basis (Fin d) F E) : Matrix (Fin d) (Fin d) F :=
  fun k l => Algebra.trace F E (b k * σ (b l))
end Alg
section Form
variable {F E : Type} [Field F] [Field E] [Algebra F E]
abbrev Idx (n d : ℕ) : Type := Fin n ⊕ ({p : Fin n × Fin n // p.1 < p.2} × Fin d)
def formB (σ : E →ₐ[F] E) {d : ℕ} (b : Module.Basis (Fin d) F E) (n : ℕ) :
    Matrix (Idx n d) (Idx n d) F :=
  Matrix.fromBlocks 1 0 0 ((1 : Matrix {p : Fin n × Fin n // p.1 < p.2} _ F) ⊗ₖ gramB σ b)
variable (R : Type) [CommRing R] [Algebra F R]
variable [TopologicalSpace R]
def toVec {d : ℕ} (b : Module.Basis (Fin d) F E) (n : ℕ)
    (x : (Fin n → R) × ({p : Fin n × Fin n // p.1 < p.2} → R ⊗[F] E)) : Idx n d → R :=
  Sum.elim x.1 fun q => (Algebra.TensorProduct.basis R b).repr (x.2 q.1) q.2
def hermVec (σ : E →ₐ[F] E) {d : ℕ} (b : Module.Basis (Fin d) F E) (n : ℕ) (S : HermR R σ n) :
    Idx n d → R :=
  toVec R b n (HaarCoord.hermCoord R σ n S)
end Form
section Meas
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} (hcm : IsCMExt F E σ)
variable (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]
  [LocallyCompactSpace R] [SecondCountableTopology R] [T2Space R]
variable [MeasurableSpace R] [BorelSpace R]
end Meas
end GlobalTheory.CompanionTheory.SW.HermSd
namespace GlobalTheory.CompanionTheory.SW
end GlobalTheory.CompanionTheory.SW


