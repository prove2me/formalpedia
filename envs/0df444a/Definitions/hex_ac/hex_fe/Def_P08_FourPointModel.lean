-- Prove2me | Definitions.hex_ac.hex_fe.Def_P08_FourPointModel
-- name    : P08_FourPointModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:43:49.014172+00:00
-- url     : https://prove2.me/theorems/acfe9873-9884-5a27-8375-fb0dfc5ba299
-- title:
--   Coverage and ordinary arcs on four integer positions of period 4r+1
-- statement:
--   Set n = 4r+1. Two integer positions x and y are near if one of x−y, x−y+n, x−y−n lies in [−r,r]. Forward length from x to y is y−x if x<y and n+y−x otherwise. An ordinary arc is legal if its forward length is positive and at most r+2 and each of 0, r, 3r, 4r is near at least one endpoint.
-- source:
--   Historical P13 workbench B/P08-four-point-tightness-194800/Proof.lean (SHA-256 a11c1b13c4d73c8bc949cfa71fe3c6dcb8b9450e88d798c494757928242a3396) and B/P08-four-point-ordinary-arcs-195800/Proof.lean (SHA-256 9d69e1b70050ad9567a209ba74c2e1203a6abf96a91bd5d14ec0482dd9daec24). Combined using their identical near predicate.

import Std

namespace FourPointRing

def near (r x y : Int) : Prop :=
  (-r ≤ x-y ∧ x-y ≤ r) ∨
  (-r ≤ x-y+(4*r+1) ∧ x-y+(4*r+1) ≤ r) ∨
  (-r ≤ x-y-(4*r+1) ∧ x-y-(4*r+1) ≤ r)

def forward (n x y : Int) : Int := if x < y then y - x else n+y-x

def atLeastOneNear (r x y z : Int) : Prop := near r x z ∨ near r y z

def legal (r x y : Int) : Prop :=
  (0 < forward (4*r+1) x y ∧ forward (4*r+1) x y ≤ r+2) ∧
  atLeastOneNear r x y 0 ∧ atLeastOneNear r x y r ∧
  atLeastOneNear r x y (3*r) ∧ atLeastOneNear r x y (4*r)

structure Profile (r : Int) : Prop where
  uncovered : ∀ c : Int, 0 ≤ c ∧ c < 4*r+1 →
    ¬ (near r 0 c ∧ near r r c ∧ near r (3*r) c ∧ near r (4*r) c)
  deleteR : near r 0 (4*r) ∧ near r (3*r) (4*r) ∧ near r (4*r) (4*r)
  deleteTriple : near r 0 0 ∧ near r r 0 ∧ near r (4*r) 0
  deleteZero : ∀ c : Int, 0 ≤ c ∧ c < 4*r+1 →
    ¬ (near r r c ∧ near r (3*r) c ∧ near r (4*r) c)
  deleteFour : ∀ c : Int, 0 ≤ c ∧ c < 4*r+1 →
    ¬ (near r 0 c ∧ near r r c ∧ near r (3*r) c)
  arcR : legal r (4*r) r
  arcSmall : r ≤ 2 → legal r r (3*r)
  arcLarge : 3 ≤ r → ∀ x : Int, x = 0 ∨ x = r ∨ x = 4*r → ¬ legal r x (3*r)

def Statement : Prop := ∀ r : Int, 1 ≤ r → Profile r

end FourPointRing


