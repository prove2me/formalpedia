-- Prove2me | Definitions.hex_bf.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValOUnramifiedDegreeOne
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValOUnramifiedDegreeOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T08:10:15.189157+00:00
-- url     : https://prove2.me/theorems/bfb13b54-9ee7-5441-967d-183eeff83525
-- title:
--   Val OUnramified Degree One
-- statement:
--   Definitions and structural lemmas for Val OUnramified Degree One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValOUnramifiedDegreeOne.lean

import Mathlib
import Definitions.hex_c5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemUnitOff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Classical NumberField IsDedekindDomain Matrix GlobalTheory.LvT GlobalTheory.LvT.Inh
open Formalism.MainNotions.product_first_zeroth_parts (Ow ten blk CSpan IntSpan wSh)
open Formalism.L2.Col (conjPrime₂ PosStar hStd UF Sp)
namespace GlobalTheory.LvT.LocUnr
variable {K : Type} [Field K] [NumberField K]
noncomputable def redInt (P : HeightOneSpectrum (𝓞 K)) :
    𝓞 K →+* IsLocalRing.ResidueField (P.valuation K).valuationSubring :=
  (IsLocalRing.residue _).comp
    ((algebraMap (𝓞 K) K).codRestrict (P.valuation K).valuationSubring (fun r => P.valuation_le_one r))
end GlobalTheory.LvT.LocUnr


