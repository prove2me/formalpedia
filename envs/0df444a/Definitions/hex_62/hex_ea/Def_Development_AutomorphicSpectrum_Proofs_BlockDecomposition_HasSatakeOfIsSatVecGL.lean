-- Prove2me | Definitions.hex_62.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasSatakeOfIsSatVecGL
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasSatakeOfIsSatVecGL
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:14:30.20316+00:00
-- url     : https://prove2.me/theorems/62eab7ab-8856-59ca-bfed-665a63e7b50d
-- title:
--   Has Satake Of Is Sat Vec GL
-- statement:
--   Definitions and structural lemmas for Has Satake Of Is Sat Vec GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasSatakeOfIsSatVecGL.lean

import Mathlib
import Definitions.hex_50.hex_1d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_ArchBaseChangeOfHyp
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_c2.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSubquotSmIndCongr
import Definitions.hex_c5.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSatakeOfIsLocComp
import Definitions.hex_7f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivOfSameSatakeParameters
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
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.Desc
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.CompanionTheory.SatComp
open GlobalTheory.LFun GlobalTheory.LGrp GlobalTheory.LFun.SatCompare
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GL (Fin n) (w.adicCompletion E)) V}
end GlobalTheory.CompanionTheory.SatComp
end


