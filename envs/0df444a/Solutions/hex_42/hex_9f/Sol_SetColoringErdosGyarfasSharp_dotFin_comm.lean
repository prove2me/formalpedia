-- Prove2me | solution 1 for SetColoringErdosGyarfasSharp.dotFin_comm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:38:00.674669+00:00
-- url     : https://prove2.me/submissions/d1121106-52c9-437f-ad80-c8cb59b1c32c

import Definitions.hex_5e.hex_c2.Def_SetColoringErdosGyarfasSharpComplete_9XZARR

open SetColoringErdosGyarfasSharp

theorem solution {q : Nat} (F : FiniteFieldOps q) :
    ∀ {k : Nat} (a b : Fin k → Fin q), dotFin F a b = dotFin F b a
  | 0, _, _ => rfl
  | _ + 1, a, b => by
    simp only [dotFin, F.mul_comm (vecHead a) (vecHead b), solution F (vecTail a) (vecTail b)]
