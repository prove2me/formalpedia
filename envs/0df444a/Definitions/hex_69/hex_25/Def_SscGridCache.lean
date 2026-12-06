-- Prove2me | Definitions.hex_69.hex_25.Def_SscGridCache
-- name    : SscGridCache
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:39.804076+00:00
-- url     : https://prove2.me/theorems/6925017c-4a27-5cc4-b715-4e443b563bee
-- title:
--   A table of Hermite jets at their original precision
-- statement:
--   Grid-indexed caches store the divided-difference result at each shift, so all output coordinates reuse the same child data in finite Hermite recovery.

import Definitions.hex_f6.hex_e6.Def_SscRationalRecovery
import Definitions.hex_5c.hex_34.Def_SscFiniteTree

namespace Ssc.D1

/-- Store each shift's interpolant in exactly one slot, retaining its precision in the type. -/
def tabulateGrid {a : ℕ} {B : Grid a → Type} (value : (s : Grid a) → B s) :
    Vector (Sigma B) (2^(a+1)) :=
  Vector.ofFn (fun i => ⟨(i.val : Grid a),value (i.val : Grid a)⟩)

def readGrid {a : ℕ} {B : Grid a → Type} (rows : Vector (Sigma B) (2^(a+1)))
    (s : Grid a) (fallback : B s) : B s :=
  let cell := rows.get ⟨s.val,s.val_lt⟩
  if h : cell.1=s then h ▸ cell.2 else fallback

namespace CallPlacement

/-- Read all coordinates from the cached child interpolants and combine them using finite
lists of exact rationals. The callback is tabulated once over the grid. -/
noncomputable def listRecover {f : Polynomial ℤ} {d k : ℕ} {G : PortNetwork (integralTower f (k+1))}
    (P : CallPlacement G) (mon : f.Monic) (low : ∀ v, Vector (ZMod (2^v)) (d+1)) (p : ℕ)
    (child : ∀ H : PortNetwork (integralTower f (k+1)), H.edges<G.edges → (v : ℕ) → SampleBlock d k v) :
    SampleBlock d k p :=
  let rows := tabulateGrid (P.blockJets mon low p child)
  Vector.ofFn (fun j => Vector.ofFn (fun i =>
    RationalJet.recover P.u G.edges p (centeredGridRep (packetCenter P.a))
      (fun s b => (((readGrid rows s [])[b]?).map (fun z => (z.get j).get i)).getD 0)))

end CallPlacement
end Ssc.D1


