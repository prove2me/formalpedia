-- Prove2me | Definitions.hex_3c.hex_73.Def_KKPSpectral_BN_Definition
-- name    : KKPSpectral_BN_Definition
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T02:45:59.330423+00:00
-- url     : https://prove2.me/theorems/3c73cbc0-4825-5c8c-bc83-76ad4676f1d2
-- title:
--   Definition
-- statement:
--   Definitions and structural lemmas for Definition, from Idris Ali Shaik; reuses five Apache-2.0 BN spectral modules by Shengtong Zhang (shaikidris/kkp-connected-spectral-counterexamples; see pinned LICENSE and formalization.yaml)'s pinned Connected counterexamples to the exact color-critical two-eigenvalue spectral bound development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Definition.lean

module
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Analysis.Matrix.Spectrum
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace BN
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable def adjacencyEigenvalues
    (G : SimpleGraph V) [DecidableRel G.Adj] : V → ℝ :=
  (G.isHermitian_adjMatrix ℝ).eigenvalues
noncomputable def adjacencyEigenvalues₀
    (G : SimpleGraph V) [DecidableRel G.Adj] : Fin (Fintype.card V) → ℝ :=
  (G.isHermitian_adjMatrix ℝ).eigenvalues₀
noncomputable def lambda1
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] : ℝ :=
  adjacencyEigenvalues₀ G ⟨0, Fintype.card_pos⟩
noncomputable def lambda2
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nontrivial V] : ℝ :=
  adjacencyEigenvalues₀ G ⟨1, Fintype.one_lt_card⟩
end BN


