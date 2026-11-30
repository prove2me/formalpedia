-- Prove2me | Definitions.hex_ef.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsHypA
-- name    : Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsHypA
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T13:14:55.225503+00:00
-- url     : https://prove2.me/theorems/efc86eea-287e-41f8-afdd-d6333d3e4491
-- title:
--   Cls Hyp A
-- statement:
--   Definitions and structural lemmas for Cls Hyp A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ClsHypA.lean

import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG
namespace Formalism.L2.G.Cmp
variable {T K : Type} [CommRing T] [CommRing K] {n : Type} [Fintype n] [DecidableEq n]
  (φ : T ≃+* K × K) (σ : T →+* T) (hσ : ∀ t, φ (σ t) = swapR K (φ t)) (Ov : Subring K) (S : Subring T)
  (hS : ∀ t, t ∈ S ↔ (φ t).1 ∈ Ov ∧ (φ t).2 ∈ Ov) (J : Matrix n n T) (Λ : Submodule S (n → T))
  (hΛ : ∀ y, y ∈ Λ ↔ ∀ z ∈ Λ, hform σ J z y ∈ S)
end Formalism.L2.G.Cmp


