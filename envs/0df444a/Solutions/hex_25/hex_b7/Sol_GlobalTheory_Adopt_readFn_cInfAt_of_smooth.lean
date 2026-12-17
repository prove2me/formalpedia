-- Prove2me | solution 1 for GlobalTheory.Adopt.readFn_cInfAt_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:05:26.857728+00:00
-- url     : https://prove2.me/submissions/b480b1bd-aa9e-4e29-9e3b-0b2a578b5da8

import Mathlib
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PnPosOfGeneratesAt
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadFnCInfAtOfSmooth
import Theorems.hex_07.hex_ce.Thm_ReadFunctionSmooth_GlobalTheory_CompanionTheory_ReadFn_cInfAt_readFn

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
namespace _root_.GlobalTheory.Adopt
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (e : ℕ) (M : Man e) (I : ManIs M Y) (f : M.Fun), M.Smooth f → ∀ σ y, CInfAt (readFn I f σ) y := by
  first | exact @ReadFunctionSmooth.GlobalTheory.CompanionTheory.ReadFn.cInfAt_readFn | exact ReadFunctionSmooth.GlobalTheory.CompanionTheory.ReadFn.cInfAt_readFn | (intros; apply ReadFunctionSmooth.GlobalTheory.CompanionTheory.ReadFn.cInfAt_readFn <;> assumption)
end _root_.GlobalTheory.Adopt
