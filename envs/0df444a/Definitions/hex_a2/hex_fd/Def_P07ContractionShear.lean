-- Prove2me | Definitions.hex_a2.hex_fd.Def_P07ContractionShear
-- name    : P07ContractionShear
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-05T17:11:50.877919+00:00
-- url     : https://prove2.me/theorems/a2fdaf52-ab03-57e3-9caa-749ea06f7f5e
-- title:
--   Coefficient contraction and vector shears for P07 four-forms
-- statement:
--   Coefficient-level contraction and elementary shear maps for eight-variable squarefree four-forms.
-- source:
--   Explicit formalization of the P07 shear-normalization step; background https://prove2.me/theorems/d47ba496-5344-5e77-8941-2cce36cea1c5

import Definitions.hex_15.hex_9a.Def_P07NormalizationShears
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Two
set_option autoImplicit false
namespace P07FourForm.Normalize

def contractionCoeffs (g : Support → Field) (x : Fin 8 → Field) (s : Support) : Field :=
  ∑ i : Fin 8, if i ∈ s then 0 else g (insert i s) * x i

def vectorShear (x : Fin 8 → Field) (a b : Fin 8) (c : Field) : Fin 8 → Field :=
  fun i => if i = a then x i + c * x b else x i

end P07FourForm.Normalize


