-- Prove2me | Definitions.hex_80.hex_5d.Def_V2ProbeEtaBridge
-- name    : V2ProbeEtaBridge
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T22:37:58.984027+00:00
-- url     : https://prove2.me/theorems/805d840f-08b5-5337-b8ae-0eaa86f1b6e1
-- title:
--   V2ProbeEtaBridge
-- statement:
--   probe rfl bridges eta2/etaTwo, e/ebook, typeI2/typeI2book

import Mathlib
import Definitions.hex_ce.hex_01.Def_TGRZ_TG6c_Eta2DDBound
import Definitions.hex_39.hex_a4.Def_TGRZ_TypeIDefs2
import Definitions.hex_78.hex_41.Def_V2D_TypeI
open MeasureTheory
open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs

theorem probe_eta (t : ℝ) : (TernaryGoldbach.Helfgott.eta2 t : ℂ) = Helfgott.etaTwo t := rfl

theorem probe_e (x : ℝ) : e x = Helfgott.ebook x := rfl

theorem probe_typeI2 (α x U V : ℝ) : typeI2 α x U V = Helfgott.typeI2book α x U V := rfl

end TernaryGoldbach.MinorArcs


