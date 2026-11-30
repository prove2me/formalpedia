-- Prove2me | Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T10:53:53.120051+00:00
-- url     : https://prove2.me/theorems/07116666-7c70-5096-9ebf-f02832dd27ce
-- title:
--   Place Eq One Of Not Mem
-- statement:
--   Definitions and structural lemmas for Place Eq One Of Not Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PlaceEqOneOfNotMem.lean

import Mathlib
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_b2.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_SemilocalProjection_HidaSetting
import Definitions.hex_8c.hex_b9.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ExistsIntSmulIsAdicIntegralInTensorBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain
namespace GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
noncomputable def gIdx {W : Type} [AddCommGroup W] (A B : AddSubgroup W) : ℝ :=
  Real.log ((B.relIndex A : ℕ) : ℝ) - Real.log ((A.relIndex B : ℕ) : ℝ)
section Index
variable {W : Type} [AddCommGroup W]
end Index
variable {L : Type} [Field L] [NumberField L]
noncomputable def locAt {W : Type} [AddCommGroup W] [Module (𝓞 L) W] (v : FinitePlace L) (A : Submodule (𝓞 L) W) :
    Submodule (𝓞 L) W :=
  haveI := v.maximalIdeal.isPrime
  Formalism.HermitianLatticesTheory.localization₂ v.maximalIdeal.asIdeal A
noncomputable def frame {n : ℕ} (T : Matrix (Fin n) (Fin n) L) : Submodule (𝓞 L) (Fin n → L) :=
  Submodule.span (𝓞 L) (Set.range fun k j => T j k)
noncomputable def glued {n : ℕ} (T : FinitePlace L → Matrix (Fin n) (Fin n) L) : Submodule (𝓞 L) (Fin n → L) :=
  ⨅ v, locAt v (frame (T v))
def UnitAt {n : ℕ} (v : FinitePlace L) (T : Matrix (Fin n) (Fin n) L) : Prop :=
  (∀ i j, v (T i j) ≤ 1) ∧ v T.det = 1
variable {n : ℕ}
end GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame


