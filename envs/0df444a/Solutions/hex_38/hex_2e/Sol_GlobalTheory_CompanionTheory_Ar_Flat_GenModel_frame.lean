-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.GenModel.frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:38:18.077598+00:00
-- url     : https://prove2.me/submissions/ba711daf-0efe-4c79-acf1-8f4210992884

import Mathlib
import Definitions.hex_8e.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLineGenOn
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_85.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_UnitAtOfIsLineGenOn
import Theorems.hex_38.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GenModel_li

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.GenModel
open AlgebraicGeometry CategoryTheory
open CptModel
namespace GlobalTheory.CompanionTheory.Ar.Flat.GenModel
theorem _root_.solution {v : Fin 2 → ℚ} (hv : v ≠ 0) (x) : (line v).IsFrameAt ![v] x := by
  exact ⟨li hv, rfl⟩
end GlobalTheory.CompanionTheory.Ar.Flat.GenModel
