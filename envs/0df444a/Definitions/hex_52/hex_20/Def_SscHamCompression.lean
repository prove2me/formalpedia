-- Prove2me | Definitions.hex_52.hex_20.Def_SscHamCompression
-- name    : SscHamCompression
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:37.75418+00:00
-- url     : https://prove2.me/theorems/5220c805-347b-5208-b174-9654ee453d28
-- title:
--   Boundary relations on active vertices
-- statement:
--   The endpoint support of a partial matching and finite colorings encoding the components of an arbitrary boundary that touch this support.

import Definitions.hex_0d.hex_25.Def_SscHamBoundaries

namespace Ssc.HamCuts

def touches {U V : Type*} (p : U → V) (R : EdgeRelation V) : Prop :=
  ∀ v, ∃ u, Relation.EqvGen R (p u) v

def boundaryOn {U V : Type*} (p : U → V) (R : EdgeRelation V) : EdgeRelation U :=
  fun x y => Relation.EqvGen R (p x) (p y)

def terminals {m n : ℕ} (src dst : Fin m → Fin n) (S : Finset (Fin m)) :=
  S.image src ∪ S.image dst

def localArcs {m n : ℕ} (src dst : Fin m → Fin n) (U : Finset (Fin n)) (T : Finset (Fin m)) :
    EdgeRelation U := fun x y => arcRelation src dst T x.val y.val

def boundaryTest {m n : ℕ} (src dst : Fin m → Fin n) (G S : Finset (Fin m))
    (anchor : terminals src dst S) (color : terminals src dst S → terminals src dst S) : Prop :=
  let accepts := fun T => Connected anchor (joined (localArcs src dst (terminals src dst S) T)
    (fun x y => color x=color y))
  accepts S ∧ ∀ T, Valid src dst G T → T.image src=S.image src → T.image dst=S.image dst →
    accepts T → S.sum Ssc.indexWeight≤T.sum Ssc.indexWeight

end Ssc.HamCuts


