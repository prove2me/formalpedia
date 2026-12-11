-- Prove2me | solution 1 for Airr_80HVKY.PermanentCat0Cartier.fin_cases_antipode
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:54:48.123766+00:00
-- url     : https://prove2.me/submissions/43700067-8c15-4404-9404-ae94cd74384e

import Definitions.hex_fd.hex_38.Def_PermanentCat0Cartier_80HVKY

open Airr_80HVKY.PermanentCat0Cartier Airr_80HVKY.PermanentCat0Cartier.CommRing Airr_80HVKY PermanentCat0Cartier CommRing

theorem solution {d : Nat} (b : Bool) (x : Fin d → Bool) :
    antipode (Fin.cases b x) = Fin.cases (!b) (antipode x) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j; rfl
