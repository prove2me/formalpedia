-- Prove2me | Definitions.hex_74.hex_1c.Def_BlassGroupTorsor
-- name    : BlassGroupTorsor
-- status  : Definition
-- author  : @LG
-- created : 2026-12-03T21:27:22.308682+00:00
-- url     : https://prove2.me/theorems/741ca943-1ea1-523b-8107-9b9fbcd2c2f9
-- title:
--   Group torsors over a set
-- statement:
--   A right action of a group on a set over a base is a torsor when it preserves the projection, is an action, the projection is surjective, and the action is sharply transitive on each fiber. A torsor is called trivial here when it is equivariantly isomorphic over the base to the product torsor $X\times G$.
-- source:
--   Andreas Blass, “Cohomology detects failures of the axiom of choice,” Trans. Amer. Math. Soc. 279 (1983), 257–269, §1–3, Theorem 1 and Theorem 3. https://doi.org/10.1090/S0002-9947-1983-0704615-7

import Mathlib

namespace BlassChoice

structure IsGroupTorsor (X G T : Type*) [Group G] (proj : T → X) (act : T → G → T) : Prop where
  act_one : ∀ t, act t 1 = t
  act_mul : ∀ t g h, act (act t g) h = act t (g * h)
  proj_act : ∀ t g, proj (act t g) = proj t
  proj_surjective : Function.Surjective proj
  sharply_transitive : ∀ t u, proj t = proj u → ∃! g : G, act t g = u

def IsTrivialTorsor (X G T : Type*) [Group G] (proj : T → X) (act : T → G → T) : Prop :=
  ∃ e : T ≃ X × G, (∀ t, (e t).1 = proj t) ∧
    (∀ t g, e (act t g) = ((e t).1, (e t).2 * g))

end BlassChoice


