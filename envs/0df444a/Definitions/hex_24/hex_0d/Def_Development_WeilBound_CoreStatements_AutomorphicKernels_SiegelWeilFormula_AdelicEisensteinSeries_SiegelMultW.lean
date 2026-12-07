-- Prove2me | Definitions.hex_24.hex_0d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicEisensteinSeries_SiegelMultW
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicEisensteinSeries_SiegelMultW
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:46:02.979935+00:00
-- url     : https://prove2.me/theorems/240d5ea7-0250-5ca0-868f-af8d75fc0a57
-- title:
--   Siegel Mult W
-- statement:
--   Definitions and structural lemmas for Siegel Mult W, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicEisensteinSeries/SiegelMultW.lean

import Definitions.hex_b3.hex_12.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicEisensteinSeries_GodementSumW
import Definitions.hex_f0.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_SiegelMultOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.RgEis GlobalTheory.CompanionTheory.SiegelFrame
namespace PositivityTheory.SiegelWeilFormula.Aeis
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
end PositivityTheory.SiegelWeilFormula.Aeis
end


