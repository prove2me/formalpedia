-- Prove2me | Definitions.hex_23.hex_eb.Def_NormalizedFiniteTransfer_Defs
-- name    : NormalizedFiniteTransfer_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T10:16:39.640029+00:00
-- url     : https://prove2.me/theorems/23ebc3a3-1c38-5b90-91e6-d96d74a5db59
-- title:
--   Exact normalized finite transfer model
-- statement:
--   The finite transfer matrix, its vacuum and centered-spin abbreviations, and its normalized quadratic form, together with exact symmetry, vacuum, eigenvector and character-coordinate identities. This is a concrete finite-dimensional model.
-- source:
--   Direct development, results/yang-mills-spectral/FiniteTransfer.lean (source SHA-256 e5c05d3d4381e2e07aef53fd7c290672bbc77720609d9f11864e5380f58d38ba); scoped finite matrix and real-analytic calculations, with no Wilson/OS construction claimed.

import Definitions.hex_5a.hex_34.Def_RGTransferCore_Defs

/-!
# Positive finite transfer in the normalized two-state model

This is the exact finite positive-transfer assembly for the concrete normalized
model, not the full Wilson/OS transfer theorem. It uses the same projected
character directions as the normalized reflection-positivity proof.
-/

namespace YangMills.WilsonTransfer

open scoped BigOperators ComplexConjugate
open Filter Topology Set

noncomputable section

/-- The reversible two-state transfer matrix at a real parameter `q`. -/
noncomputable def finiteTransfer (q : ℝ) := YangMills.RGRedTeam.transfer q



/-- Vacuum averaging and the centered-spin projection used in the normalized
reflection-positivity character calculation. -/
abbrev vacuumProjection := YangMills.RGRedTeam.vacuumProj
abbrev centeredSpin := YangMills.RGRedTeam.spin





/-- The normalized, positive-time quadratic form in normalized units, not a
Langevin-time or continuum-Hamiltonian quadratic form. -/
noncomputable def quadraticForm (q : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ((x 0 + x 1)^2 + q * (x 0 - x 1)^2)












end

end YangMills.WilsonTransfer


