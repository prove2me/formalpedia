-- Prove2me | solution 1 for P2M_GlobalTheory_TanBaseChange_list_prod_comp__d44cb3e9f561
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T06:10:32.309767+00:00
-- url     : https://prove2.me/submissions/af7c7bcc-c432-4729-9a08-43fbb1970c58

import Mathlib
set_option maxHeartbeats 400000

open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
noncomputable section
open MonoidalCategory CartesianMonoidalCategory MonObj

theorem solution {X0 : Scheme.{0}} {G : Over X0} [MonObj G] {T T' : Over X0} (f : T' ⟶ T)
    (L : List (T ⟶ G)) : (L.map (f ≫ ·)).prod = f ≫ L.prod := by
  induction L with
  | nil => simp [MonObj.comp_one]
  | cons a L ih => simp [ih, MonObj.comp_mul]
