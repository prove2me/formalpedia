-- Prove2me | solution 1 for ElliottHalberstam.referenceLevel_EH
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:25:08.508952+00:00
-- url     : https://prove2.me/submissions/5c44cee6-f2ab-48b5-aff0-ea881d897945

import Mathlib
import Definitions.hex_f1.hex_a6.Def_EH_Level05005
import Theorems.hex_cc.hex_fb.Thm_ElliottHalberstam_bombieriVinogradov

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

/-- The conjecture contains the Bombieri–Vinogradov range. -/
theorem ElliottHalberstamConjecture.bombieriVinogradov (h : ElliottHalberstamConjecture) :
    BombieriVinogradovStatement :=
  fun θ hθ ↦ h θ (by linarith)

theorem ElliottHalberstamConjecturePsi.bombieriVinogradov (h : ElliottHalberstamConjecturePsi) :
    BombieriVinogradovStatementPsi :=
  fun θ hθ ↦ h θ (by linarith)

end ElliottHalberstam
end

open Finset
open scoped Classical
open ElliottHalberstam
theorem solution : EHLevel referenceLevel :=
  bombieriVinogradov _ (by norm_num [referenceLevel])
