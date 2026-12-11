-- Prove2me | solution 1 for Airr_80HVKY.PermanentCat0Cartier.cubeSum_antipode
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:55:04.642026+00:00
-- url     : https://prove2.me/submissions/dccfc631-7729-4c7e-bd9b-9b39bcc228d3

import Definitions.hex_fd.hex_38.Def_PermanentCat0Cartier_80HVKY
import Theorems.hex_34.hex_9c.Thm_Airr_80HVKY_PermanentCat0Cartier_fin_cases_antipode

open Airr_80HVKY.PermanentCat0Cartier Airr_80HVKY.PermanentCat0Cartier.CommRing Airr_80HVKY PermanentCat0Cartier CommRing

theorem solution : ∀ (dim : Nat) (f : (Fin dim → Bool) → Int),
    cubeSum dim (fun x => f (antipode x)) = cubeSum dim f
  | 0, f => by
      simp only [cubeSum]
      have heq : antipode (fun i : Fin 0 => Fin.elim0 i) = (fun i : Fin 0 => Fin.elim0 i) := by
        funext i; exact Fin.elim0 i
      rw [heq]
  | d + 1, f => by
      simp only [cubeSum]
      have h0 : cubeSum d (fun x => f (antipode (Fin.cases false x)))
              = cubeSum d (fun x => f (Fin.cases true (antipode x))) := by
        have hf : (fun x => f (antipode (Fin.cases false x)))
                = (fun x => f (Fin.cases true (antipode x))) := by
          funext x; rw [fin_cases_antipode]; rfl
        rw [hf]
      have h1 : cubeSum d (fun x => f (antipode (Fin.cases true x)))
              = cubeSum d (fun x => f (Fin.cases false (antipode x))) := by
        have hf : (fun x => f (antipode (Fin.cases true x)))
                = (fun x => f (Fin.cases false (antipode x))) := by
          funext x; rw [fin_cases_antipode]; rfl
        rw [hf]
      rw [h0, h1, solution d (fun x => f (Fin.cases true x)),
          solution d (fun x => f (Fin.cases false x))]
      omega
