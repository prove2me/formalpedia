-- Prove2me | solution 2 for Rudin.ch11_measurable_ops
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:28:18.868842+00:00
-- url     : https://prove2.me/submissions/ae9b25c9-c52d-4af0-9a84-1c0268238dbd

import Mathlib
import Definitions.hex_19.hex_2a.Def_Rudin_ch11_L2

open Filter Topology MeasureTheory
open Rudin
theorem solution {X : Type*} [MeasurableSpace X] (f g : X → ℝ)
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => |f x|) ∧ Measurable (fun x => f x + g x) ∧
      Measurable (fun x => f x * g x) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
