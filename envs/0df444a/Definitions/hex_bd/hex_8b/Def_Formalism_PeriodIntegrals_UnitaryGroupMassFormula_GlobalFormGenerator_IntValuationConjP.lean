-- Prove2me | Definitions.hex_bd.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GlobalFormGenerator_IntValuationConjP
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GlobalFormGenerator_IntValuationConjP
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T08:23:05.674462+00:00
-- url     : https://prove2.me/theorems/bd8b4c34-af01-4001-816e-6e66f22b6a21
-- title:
--   Int Valuation Conj P
-- statement:
--   Definitions and structural lemmas for Int Valuation Conj P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GlobalFormGenerator/IntValuationConjP.lean

import Definitions.hex_85.hex_89.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host Formalism.L2.Host.CharEx
namespace PI.GlobFormGenW
section Ext
open WithZero
end Ext
variable {L : Type} [Field L] [NumberField L]
def conjPrime₂ (σ : 𝓞 L ≃+* 𝓞 L) (P : HeightOneSpectrum (𝓞 L)) : HeightOneSpectrum (𝓞 L) :=
  HeightOneSpectrum.comap (σ : 𝓞 L →+* 𝓞 L) σ.surjective P
end PI.GlobFormGenW


