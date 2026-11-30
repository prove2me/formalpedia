-- Prove2me | Definitions.hex_d8.hex_f3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HyperbolicUnitaryStabilizerCocompact
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HyperbolicUnitaryStabilizerCocompact
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T20:00:26.348261+00:00
-- url     : https://prove2.me/theorems/d8f3cf82-aec6-50d7-a60d-4a757246e0fe
-- title:
--   Hyperbolic Unitary Stabilizer Cocompact
-- statement:
--   Definitions and structural lemmas for Hyperbolic Unitary Stabilizer Cocompact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/HyperbolicUnitaryStabilizerCocompact.lean

import Mathlib
import Definitions.hex_3a.hex_c5.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_HypJ
import Definitions.hex_1c.hex_54.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicPrimitiveVectorCompactRescaleStatement
import Definitions.hex_12.hex_11.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramOrbitCompactRepresentativeStatement
import Definitions.hex_b7.hex_b5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HyperbolicAndBlockOneNondegenerateStatement
import Definitions.hex_1f.hex_61.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicUnitaryGroupLocallyCompactStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_14.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
namespace GlobalTheory.CompanionTheory.SW.Iwa
section Alg
variable {K : Type} [CommRing K] {N : ℕ}
def dualV (s : K →+* K) (Li : Matrix (Fin N) (Fin N) K) (z : Fin N → K) : Fin N → K :=
  fun i => s ((z ᵥ* Li) i)
def partner (s : K →+* K) (L Li : Matrix (Fin N) (Fin N) K) (half : K) (z w : Fin N → K) : Fin N → K :=
  dualV s Li z - (half * hform s L (dualV s Li z) (dualV s Li z)) • w
variable [TopologicalSpace K] [IsTopologicalRing K]
end Alg
section Tens
variable {F E : Type} [Field F] [Field E] [Algebra F E]
end Tens
def frame (E : Type) [Field E] (M : ℕ) : Fin 2 → Fin (M + 2) → E :=
  ![Pi.single 0 1, Pi.single (Fin.succ 0) 1]
section Core
variable {K : Type} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] {N : ℕ}
end Core
def actV {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
    (σ : E →ₐ[F] E) {N : ℕ} (J : Matrix (Fin N) (Fin N) E) (g : HA R σ J) (v : Fin N → R ⊗[F] E) :
    Fin N → R ⊗[F] E :=
  (HA.mat R σ J g : Matrix (Fin N) (Fin N) (R ⊗[F] E)).mulVec v
end GlobalTheory.CompanionTheory.SW.Iwa


