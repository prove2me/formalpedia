-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS22.seam_checks
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:01:24.145851+00:00
-- url     : https://prove2.me/submissions/33731985-26af-4388-acea-5215d383498b

import Mathlib
import Definitions.hex_62.hex_9f.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Seam

open NetworkEquilibriumCLS.LinearNash.FGHS22 NetworkEquilibriumCLS.LinearNash.FGHS22.Seam

namespace SeamChecks
theorem vcheck : (allT.all fun tL => allT.all fun tR => !(Rcls tL == Lcls tR) ||
    (hi.all fun a => rowPairs.all fun bb => fl.all fun B => fl.all fun T =>
      labCheck (albl tL a bb.1) (albl tL a bb.2) (albl tR 0 bb.1) (albl tR 0 bb.2) false false
        (B && bb.1 == 0) (T && bb.2 == 18))) = true := by decide +kernel

theorem hcheck : (allT.all fun tB => allT.all fun tT => !(Tcls tB == Bcls tT) ||
    (hi.all fun b => rowPairs.all fun aa => fl.all fun L => fl.all fun R =>
      labCheck (albl tB aa.1 b) (albl tT aa.1 0) (albl tB aa.2 b) (albl tT aa.2 0)
        (L && (aa.1 == 0 && e2s tB && e2s tT)) (R && aa.2 == 18) false false)) = true := by decide +kernel

theorem ccheck : (hi.all fun a => hi.all fun b => allT.all fun t =>
    albl t a b == kL && albl t a 0 == kL && (e2s t || (albl t 0 b == kL && albl t 0 0 == kL))) = true := by
  decide +kernel

theorem ccheck2 : labCheck kL kL kL kL false false false false = true := by decide +kernel

end SeamChecks

theorem solution :
    (allT.all fun tL => allT.all fun tR => !(Rcls tL == Lcls tR) ||
    (hi.all fun a => rowPairs.all fun bb => fl.all fun B => fl.all fun T =>
      labCheck (albl tL a bb.1) (albl tL a bb.2) (albl tR 0 bb.1) (albl tR 0 bb.2) false false
        (B && bb.1 == 0) (T && bb.2 == 18))) = true ∧
    (allT.all fun tB => allT.all fun tT => !(Tcls tB == Bcls tT) ||
    (hi.all fun b => rowPairs.all fun aa => fl.all fun L => fl.all fun R =>
      labCheck (albl tB aa.1 b) (albl tT aa.1 0) (albl tB aa.2 b) (albl tT aa.2 0)
        (L && (aa.1 == 0 && e2s tB && e2s tT)) (R && aa.2 == 18) false false)) = true ∧
    (hi.all fun a => hi.all fun b => allT.all fun t =>
    albl t a b == kL && albl t a 0 == kL && (e2s t || (albl t 0 b == kL && albl t 0 0 == kL))) = true ∧
    labCheck kL kL kL kL false false false false = true :=
  ⟨SeamChecks.vcheck, SeamChecks.hcheck, SeamChecks.ccheck, SeamChecks.ccheck2⟩
