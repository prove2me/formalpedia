-- Prove2me | Definitions.hex_68.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Tpr
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_Tpr
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T05:56:19.526949+00:00
-- url     : https://prove2.me/theorems/68d18b21-a39d-5e10-8c09-7f8dbdc46993
-- title:
--   Tpr
-- statement:
--   Definitions and structural lemmas for Tpr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/Tpr.lean

import Mathlib
import Definitions.hex_b4.hex_8e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__WignerVanishingGL_a065ac49061e0780
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep Formalism.REAL
namespace GlobalTheory.WigAlg
def cx {E : Type} [Field E] {a : ℕ} {N : Type} [AddCommGroup N] [Module ℂ N] (τ : E →+* ℂ) (φ : Lie E a → N)
    (i j : Fin a) : N :=
  (1 / 2 : ℂ) • (φ (toL (Matrix.single i j (atEmb τ 1))) - Complex.I • φ (toL (Matrix.single i j (atEmb τ Complex.I))))
def tpr {M : Type} [AddCommGroup M] [Module ℂ M] {n : ℕ} (A B : Fin n → Fin n → Module.End ℂ M) (p r : ℕ)
    (φ : Fin n → Fin n → M) : M :=
  ∑ x, ∑ y, ∑ z, epow A p x y (epow B r x z (φ y z))
end GlobalTheory.WigAlg
end


