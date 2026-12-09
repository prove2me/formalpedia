-- Prove2me | Definitions.hex_81.hex_68.Def_Formalism_LocalToGlobal_Columns_QthConjClose
-- name    : Formalism_LocalToGlobal_Columns_QthConjClose
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-09T20:53:29.151301+00:00
-- url     : https://prove2.me/theorems/8168ed14-f5b4-5d0f-b024-29adf8fc175a
-- title:
--   Qth Conj Close
-- statement:
--   Definitions and structural lemmas for Qth Conj Close, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/QthConjClose.lean

import Definitions.hex_99.hex_fd.Def_Formalism_LocalToGlobal_Columns_QthPrincInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Conj
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ) (hq0 : (q : E) ≠ 0)
def QClose {m : ℕ} (W : Sp E m ≃ₗ[E] Sp E m) : Prop :=
  ∀ i j, P.valuation E ((((toGLm E m W : GL (Fin m) E) : Matrix (Fin m) (Fin m) E) - 1) i j) ≤ P.valuation E (q : E)
end Conj
end Formalism.L2.Col


