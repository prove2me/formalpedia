-- Prove2me | Definitions.hex_01.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpCovOf
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpCovOf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T17:07:10.36787+00:00
-- url     : https://prove2.me/theorems/01e2324a-48ab-59ae-ac40-9a83c1619fda
-- title:
--   Amp Cov Of
-- statement:
--   Definitions and structural lemmas for Amp Cov Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AmpCovOf.lean

import Mathlib
import Definitions.hex_31.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KernelOfEmbedding
import Definitions.hex_c7.hex_01.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpFibreConstOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
  Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.Vanish Formalism.L2.SG.Pf.FibreCounting
namespace Formalism.L2.SG.Pf.KernelOfEmbedding
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
variable {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup V']
  [InnerProductSpace ℂ V']
end Gen
section Amp
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
end Amp
end Formalism.L2.SG.Pf.KernelOfEmbedding


