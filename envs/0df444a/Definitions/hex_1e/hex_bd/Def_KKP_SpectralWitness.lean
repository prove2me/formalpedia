-- Prove2me | Definitions.hex_1e.hex_bd.Def_KKP_SpectralWitness
-- name    : KKP_SpectralWitness
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T11:58:07.866191+00:00
-- url     : https://prove2.me/theorems/1ebdfb81-e41b-5002-8866-3bf611529cf9
-- title:
--   Spectral Witness
-- statement:
--   Definitions and structural lemmas for Spectral Witness, from Idris Ali Shaik; reuses five Apache-2.0 BN spectral modules by Shengtong Zhang (shaikidris/kkp-connected-spectral-counterexamples; see pinned LICENSE and formalization.yaml)'s pinned Connected counterexamples to the exact color-critical two-eigenvalue spectral bound development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/SpectralWitness.lean

module
public import Definitions.hex_66.hex_84.Def_KKP_Witness
public import Definitions.hex_32.hex_c1.Def_KKP_Compression
public import Definitions.hex_ce.hex_53.Def_KKP_Certificate
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace KKP
open Matrix
noncomputable def normalizeVector {n : Type*} [Fintype n] (u : n → ℝ) : n → ℝ :=
  (Real.sqrt (u ⬝ᵥ u))⁻¹ • u
noncomputable def witnessPlane (s : ℕ) : Matrix (BridgeVertex s) (Fin 2) ℝ :=
  fun v i => if i = 0 then normalizeVector (witnessU s) v else normalizeVector (witnessV s) v
noncomputable def compressionOffDiagonal (s : ℕ) : ℝ :=
  3 * (s : ℝ) / (Real.sqrt (3 * (s : ℝ)) * Real.sqrt ((s : ℝ) * (37 * (s : ℝ) - 1)))
end KKP


