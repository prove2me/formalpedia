-- Prove2me | Definitions.hex_d4.hex_e6.Def_UnitaryProducts_Spectral_BandTransfer
-- name    : UnitaryProducts_Spectral_BandTransfer
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:19:57.38218+00:00
-- url     : https://prove2.me/theorems/d4e66a8f-fb1f-5380-a077-d2864b87ca29
-- title:
--   Band Transfer
-- statement:
--   Definitions and structural lemmas for Band Transfer, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/BandTransfer.lean

module
public import Definitions.hex_bc.hex_d7.Def_UnitaryProducts_Spectral_EndpointTransfer
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator Topology
open Set Filter
namespace UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
def IsBand {A : 𝕄} (hA : A.IsHermitian) (S : Finset (Fin d)) : Prop :=
  S.Nonempty ∧ Sᶜ.Nonempty ∧ ∃ m r : ℝ, ∀ i, i ∈ S ↔ |hA.eigenvalues i-m| ≤ r
noncomputable def bandGap {A : 𝕄} (hA : A.IsHermitian) {S : Finset (Fin d)} (hS : IsBand hA S) :
    ℝ :=
  UnitaryProducts.finiteSpectralDistance hA.eigenvalues hA.eigenvalues S Sᶜ hS.1 hS.2.1
noncomputable def bandProj (S : Finset (Fin d)) (A : 𝕄) : 𝕄 :=
  if h : A.IsHermitian then
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)).symm
      (∑ i ∈ S, InnerProductSpace.rankOne ℂ (h.eigenvectorBasis i) (h.eigenvectorBasis i))
  else 0
end UnitaryProducts.Paper


