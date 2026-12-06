-- Prove2me | Definitions.hex_f3.hex_71.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_BaseChangeWeyl_ContinuousRingHom
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_BaseChangeWeyl_ContinuousRingHom
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:19:25.486596+00:00
-- url     : https://prove2.me/theorems/f3716d40-332c-5d75-8696-24f76d416b19
-- title:
--   Continuous Ring Hom
-- statement:
--   Definitions and structural lemmas for Continuous Ring Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/BaseChangeWeyl/ContinuousRingHom.lean

import Definitions.hex_fd.hex_bd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SatIndepOf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Topology WithZero
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Rg.BcB.F.LemB
namespace ConjugationUpperEntries
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))
instance compat : (Valued.v : Valuation (w.adicCompletion E) (WithZero (Multiplicative ℤ))).Compatible :=
  Valuation.Compatible.ofValuation _
end ConjugationUpperEntries
end PositivityTheory.Rg.BcB.F.LemB
end


