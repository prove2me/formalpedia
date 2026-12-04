-- Prove2me | Definitions.hex_68.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitaryCommuting
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitaryCommuting
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T18:44:46.226155+00:00
-- url     : https://prove2.me/theorems/68358983-10de-5150-976e-a9b9366f320d
-- title:
--   Exists Unitary Commuting
-- statement:
--   Definitions and structural lemmas for Exists Unitary Commuting, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitaryCommuting.lean

import Mathlib
import Definitions.hex_b5.hex_da.Def_GroundTheory_AutomorphicForms_RealGroupsIwasawa
import Definitions.hex_08.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyPfLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder InnerProductSpace
namespace GlobalTheory.CompanionTheory.WittIwasawa
section Eigen
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
noncomputable def halfProj (T : V →ₗ[ℂ] V) (s : ℂ) : V →ₗ[ℂ] V :=
  (1 / 2 : ℂ) • (LinearMap.id + s • T)
variable [FiniteDimensional ℂ V]
end Eigen
section Columns
variable {n : ℕ} {κ : Type*}
noncomputable def col (A : Matrix (Fin n) κ ℂ) (a : κ) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun i => A i a)
end Columns
end GlobalTheory.CompanionTheory.WittIwasawa


