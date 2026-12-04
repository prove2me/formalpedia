-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.HookProductDictionary.hookProduct_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:50:48.581272+00:00
-- url     : https://prove2.me/submissions/89b5988b-b1e3-496d-8a1c-afeda6ef489a

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_cc.hex_14.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HookProductDictionary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HookProductDictionary
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.FWT Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.IndefiniteRowSideFullHecke.HookProductDictionary
theorem _root_.solution (n : ℕ) (a : ℕ → ℕ) : 0 < hookProduct n a :=
  Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => by
    have := Finset.mem_range.1 hj
    omega
end GlobalTheory.IndefiniteRowSideFullHecke.HookProductDictionary
