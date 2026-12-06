-- Prove2me | Definitions.hex_31.hex_0d.Def_SscHamDecision
-- name    : SscHamDecision
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:54.831214+00:00
-- url     : https://prove2.me/theorems/310d3c35-01be-53dc-a99f-957e003983b4
-- title:
--   Finite connectivity and membership procedures
-- statement:
--   Undirected reachability by finite expansion. A minimum partial matching is tested using colorings of its endpoint support and alternate edge sets of the same size.

import Definitions.hex_52.hex_20.Def_SscHamCompression

namespace Ssc.HamCuts

def expand {V : Type*} [Fintype V] [DecidableEq V] (e : V→V→Bool) (S : Finset V) : Finset V :=
  S ∪ Finset.univ.filter (fun y => ∃ x∈S, e x y=true ∨ e y x=true)

def flood {V : Type*} [Fintype V] [DecidableEq V] (e : V→V→Bool) (root : V) : ℕ → Finset V
  | 0 => {root}
  | k+1 => expand e (flood e root k)

def connectTest {V : Type*} [Fintype V] [DecidableEq V] (e : V→V→Bool) (root : V) : Bool :=
  decide (flood e root (Fintype.card V)=Finset.univ)

def validBits {m n : ℕ} (src dst : Fin m → Fin n) (G T : Finset (Fin m)) : Bool :=
  decide (T⊆G ∧ (T.image src).card=T.card ∧ (T.image dst).card=T.card)

def testColor {m n : ℕ} (src dst : Fin m → Fin n) (G S : Finset (Fin m))
    (anchor : terminals src dst S) (c : terminals src dst S → terminals src dst S) : Bool :=
  let good := fun T : Finset (Fin m) => connectTest (fun x y =>
    decide ((∃ i∈T, src i=x.val ∧ dst i=y.val) ∨ c x=c y)) anchor
  good S && decide (∀ T∈(Finset.univ : Finset (Fin m)).powersetCard S.card,
    validBits src dst G T=true → T.image src=S.image src → T.image dst=S.image dst →
      good T=true → S.sum Ssc.indexWeight ≤ T.sum Ssc.indexWeight)

/-- Finite membership test. A separate implementation is needed for the tape-space bound. -/
def boundaryCheck {m n : ℕ} (src dst : Fin m → Fin n) (G S : Finset (Fin m)) : Bool :=
  if live : (terminals src dst S).Nonempty then
    let U := terminals src dst S
    let a : U := ⟨U.min' live,U.min'_mem live⟩
    validBits src dst G S && decide (∃ c : U→U, testColor src dst G S a c=true)
  else true

end Ssc.HamCuts


