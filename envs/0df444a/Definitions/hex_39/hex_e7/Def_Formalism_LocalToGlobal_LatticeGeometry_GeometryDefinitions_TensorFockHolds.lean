-- Prove2me | Definitions.hex_39.hex_e7.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_TensorFockHolds
-- name    : Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_TensorFockHolds
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T04:56:57.43442+00:00
-- url     : https://prove2.me/theorems/39e7eb99-fa63-5ce6-99bf-61252f71194e
-- title:
--   Tensor Fock Holds
-- statement:
--   Definitions and structural lemmas for Tensor Fock Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeometryDefinitions/TensorFockHolds.lean

import Definitions.hex_46.hex_9d.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_KroneckerProductDet
import Definitions.hex_0b.hex_30.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ProdFactorialSupportSubSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MvPolynomial
open scoped Kronecker
noncomputable section
namespace Formalism.L2.Geo.Def
namespace KroneckerDeterminant
variable {R T : Type} [CommRing R] [Fintype T] [DecidableEq T] {I : T → Type} [∀ τ, Fintype (I τ)]
  [∀ τ, DecidableEq (I τ)] (A : ∀ τ, Matrix (I τ) (I τ) R)
def Ms (s : Finset T) : Matrix (∀ τ, I τ) (∀ τ, I τ) R :=
  Matrix.of fun i j => if (∀ τ, τ ∉ s → i τ = j τ) then ∏ τ ∈ s, A τ (i τ) (j τ) else 0
def Ba (a : T) : Matrix (∀ τ, I τ) (∀ τ, I τ) R :=
  Matrix.of fun i j => if (∀ τ, τ ≠ a → i τ = j τ) then A a (i a) (j a) else 0
end KroneckerDeterminant
namespace TensorFockForm
open Formalism.REAL
variable {T σ : Type} [Fintype T] [DecidableEq T]
def emb (g : T → σ →₀ ℕ) : T × σ →₀ ℕ := ∑ τ, Finsupp.mapDomain (Prod.mk τ) (g τ)
end TensorFockForm
end Formalism.L2.Geo.Def


