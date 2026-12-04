-- Prove2me | Definitions.hex_e2.hex_ce.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiPf
-- name    : Formalism_LocalToGlobal_Columns_ChainLawPhiPf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T01:12:57.647786+00:00
-- url     : https://prove2.me/theorems/e2ce54d5-3d6f-59b9-9172-56971f843437
-- title:
--   Chain Law Phi Pf
-- statement:
--   Definitions and structural lemmas for Chain Law Phi Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiPf.lean

import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
import Definitions.hex_5d.hex_8d.Def_Formalism_LocalToGlobal_Columns_OcbTIntOfStab
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
section ClPfAssoc
variable {k : Type} [CommRing k]
end ClPfAssoc
section ClPfE
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
def clPfRed (P : HeightOneSpectrum (𝓞 E)) (q k₀ c' n' c n : ℕ) (x : HomE E (n' + c') (n + c)) : ℕ → ℕ → 𝓞 E ⧸ P.asIdeal :=
  fun p p' => redP P (LocE.entB q k₀ c' n' c n (fun i => i + 1) (fun i => i + 1) x p p')
end ClPfE
section ClPfCast
variable {k : Type} [CommRing k] {k₀ rS r t : ℕ}
end ClPfCast
section ClPfVal
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
end ClPfVal
section ClPfLaw
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K]
end ClPfLaw
end Formalism.L2.Col


