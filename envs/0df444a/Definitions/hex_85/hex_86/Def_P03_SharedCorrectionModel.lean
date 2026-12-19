-- Prove2me | Definitions.hex_85.hex_86.Def_P03_SharedCorrectionModel
-- name    : P03_SharedCorrectionModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T20:56:44.075272+00:00
-- url     : https://prove2.me/theorems/8586d89f-b5cf-568d-bb3e-70a3546f09e0
-- title:
--   Shared Boolean correction on a finite block list
-- statement:
--   Defines list parity, raw bits, support-bit parity and per-block correction by a common Boolean bit.
-- source:
--   GitLab research/p13-prove2me-formalization, commit 73402ae966a954221d874d8ec833ae472f98c19a, .github/research/formalization/P13/A/workbench/P03-shared-correction-list-213300/Proof.lean; fixed original event 1028b2b7119256280201bf1f9ce71f5f98d45e4a.

import Std

namespace P03GeneralCorrection

def parity (l : List Bool) : Bool := l.foldr Bool.xor false
def raw (l : List (Bool × Bool)) : Bool := parity (l.map Prod.fst)
def support (l : List (Bool × Bool)) : Bool := parity (l.map Prod.snd)
def corrected (w : Bool) (l : List (Bool × Bool)) : Bool :=
  parity (l.map (fun p => Bool.xor p.1 (p.2 && w)))

def Statement : Prop :=
  (∀ (w : Bool) (l : List (Bool × Bool)),
    corrected w l = Bool.xor (raw l) (support l && w) ∧
    Bool.xor (corrected w l) (support l && w) = raw l) ∧
  (∀ (w p : Bool), (w = false → p = false) → Bool.xor p (p && w) = false)

end P03GeneralCorrection


