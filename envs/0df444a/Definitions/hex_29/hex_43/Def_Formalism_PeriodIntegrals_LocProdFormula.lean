-- Prove2me | Definitions.hex_29.hex_43.Def_Formalism_PeriodIntegrals_LocProdFormula
-- name    : Formalism_PeriodIntegrals_LocProdFormula
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T13:28:07.458057+00:00
-- url     : https://prove2.me/theorems/2943f8b2-c2eb-4022-9d9d-9b46c243da10
-- title:
--   Loc Prod Formula
-- statement:
--   Definitions and structural lemmas for Loc Prod Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/LocProdFormula.lean

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
namespace PI
def LocProdFormula : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E], Module.finrank F E = 2 →
    ∀ (sig : E →ₐ[F] E) (atP : ∀ p : HeightOneSpectrum (𝓞 F), Formalism.MainNotions.S.Loc.LocAt F E sig p)
      (M : ∀ p : HeightOneSpectrum (𝓞 F), Formalism.MainNotions.S.Loc.Model (atP p).Fp (atP p).Ep), (∀ p, (M p).OK) →
      ∀ x : E, x ≠ 0 → ∏ᶠ p, (M p).modK ((atP p).ιE x) = (((|Algebra.norm ℚ x| : ℚ)) : ℝ)⁻¹
end PI


