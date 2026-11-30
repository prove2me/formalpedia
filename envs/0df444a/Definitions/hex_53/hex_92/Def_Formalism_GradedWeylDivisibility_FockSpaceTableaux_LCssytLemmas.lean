-- Prove2me | Definitions.hex_53.hex_92.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LCssytLemmas
-- name    : Formalism_GradedWeylDivisibility_FockSpaceTableaux_LCssytLemmas
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-22T16:56:56.787323+00:00
-- url     : https://prove2.me/theorems/53929895-a66a-400d-9790-06c2dca49afd
-- title:
--   LCssyt Lemmas
-- statement:
--   Definitions and structural lemmas for LCssyt Lemmas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GradedWeylDivisibility/FockSpaceTableaux/LCssytLemmas.lean

import Definitions.hex_39.hex_1e.Def_Formalism_GradedWeylDivisibility_StatementC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset
noncomputable section
namespace Formalism.GradedWeylDivisibility
theorem lcssyt_consSz {n K h : ℕ} (hh : h ≤ n) (sz : Fin K → ℕ) (hsz : ∀ k, sz k ≤ n) :
    ∀ k : Fin (K + 1), (Fin.cons h sz : Fin (K + 1) → ℕ) k ≤ n := by
  intro k
  refine Fin.cases ?_ (fun i => ?_) k
  · simpa using hh
  · simpa using hsz i
def lcssyt_consI {r K h : ℕ} (sz : Fin K → ℕ) (c : Fin h → Fin r) (I : ∀ k, Fin (sz k) → Fin r) :
    ∀ k : Fin (K + 1), Fin ((Fin.cons h sz : Fin (K + 1) → ℕ) k) → Fin r :=
  fun k => Fin.cases (motive := fun k => Fin ((Fin.cons h sz : Fin (K + 1) → ℕ) k) → Fin r) c I k
end Formalism.GradedWeylDivisibility


