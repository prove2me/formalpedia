-- Prove2me | Definitions.hex_f6.hex_4c.Def_CompanionTheory_AutomorphicTheory_SiegelUnitTheory_ClassNumberMass
-- name    : CompanionTheory_AutomorphicTheory_SiegelUnitTheory_ClassNumberMass
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-09T00:28:34.251579+00:00
-- url     : https://prove2.me/theorems/f64c483d-7a72-5a48-a405-96d390896a2e
-- title:
--   Class Number Mass
-- statement:
--   Definitions and structural lemmas for Class Number Mass, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/SiegelUnitTheory/ClassNumberMass.lean

import Mathlib
import Definitions.hex_82.hex_3f.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PacketStatementOfIndependence
import Definitions.hex_2f.hex_51.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicQuotientVolumeEqOfSignatureRankIndep
import Definitions.hex_60.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VolumeRatio
import Definitions.hex_d1.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryVolumeEqRankMassAllSignatures
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace CompanionTheory.HU
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.StandardLattice Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def SiegelOneAll : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E),
      Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsHermND σ J → SW1b2 F E σ M J
end CompanionTheory.HU


