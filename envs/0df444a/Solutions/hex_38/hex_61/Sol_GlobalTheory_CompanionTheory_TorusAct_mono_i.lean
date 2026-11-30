-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorusAct.mono_i
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:43:40.515535+00:00
-- url     : https://prove2.me/submissions/56c133a4-f5b8-4469-a326-0beaf3c954ef

import Mathlib
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_ac.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusExtensionModuleStructure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusAct
variable {K : Type} [Field K] {G : Over (Sp K)} [GrpObj G]
namespace GlobalTheory.CompanionTheory.TorusAct
theorem _root_.solution (τ : TorusExtension G) : letI := τ.addCommGroup; letI := τ.grpB; Mono τ.i := by
  letI := τ.addCommGroup
  letI := τ.grpB
  exact ⟨fun g h e => τ.isKernel.hom_ext e (toUnit_unique _ _)⟩
end GlobalTheory.CompanionTheory.TorusAct
