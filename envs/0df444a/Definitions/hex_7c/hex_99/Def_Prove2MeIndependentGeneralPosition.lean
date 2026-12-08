-- Prove2me | Definitions.hex_7c.hex_99.Def_Prove2MeIndependentGeneralPosition
-- name    : Prove2MeIndependentGeneralPosition
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:39:54.264626+00:00
-- url     : https://prove2.me/theorems/7c991cda-950c-5ebb-a85b-4f822240b923
-- title:
--   Independent general-position Nordhaus–Gaddum bounds — definitions
-- statement:
--   Both colorings are proper. The second additionally forbids a same-color triple along a shortest path. Reachability keeps disconnected pairs out of the shortest-path test.
-- source:
--   Chandran, Di Stefano, Haritha, Thomas and Tuite, Conjecture 9.3, https://arxiv.org/html/2408.13494v2#S9

import Mathlib

namespace Prove2MeIndependentGeneralPosition

def Proper {n k : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → Fin k) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → f x ≠ f y

def GeneralPosition {n k : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → Fin k) : Prop :=
  ∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z → f x = f y → f y = f z →
    G.Reachable x y → G.Reachable y z →
    G.dist x z ≠ G.dist x y + G.dist y z

noncomputable def ordinary {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k : ℕ | ∃ f : Fin n → Fin k, Proper G f}

noncomputable def gamma {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k : ℕ | ∃ f : Fin n → Fin k, Proper G f ∧ GeneralPosition G f}

end Prove2MeIndependentGeneralPosition


