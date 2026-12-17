-- Prove2me | solution 1 for GlobalTheory.T.readFn_cInfAt_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:32:01.55626+00:00
-- url     : https://prove2.me/submissions/db5f1f2f-8535-4cf4-bc38-822928ee5a1c

import Mathlib
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadFnCInfAtOfSmooth
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PnPosOfGeneratesAt
import Definitions.hex_02.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadFnCInfAtOfSmoothStatement
import Theorems.hex_25.hex_b7.Thm_GlobalTheory_Adopt_readFn_cInfAt_of_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CxPts GlobalTheory.Mean4O.CombForm
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (e : ℕ) (M : Man e) (I : ManIs M Y) (f : M.Fun), M.Smooth f → ∀ σ y, CInfAt (readFn I f σ) y := by
  first | exact @GlobalTheory.Adopt.readFn_cInfAt_of_smooth | exact GlobalTheory.Adopt.readFn_cInfAt_of_smooth | (intros; apply GlobalTheory.Adopt.readFn_cInfAt_of_smooth <;> assumption)
end _root_.GlobalTheory.T
