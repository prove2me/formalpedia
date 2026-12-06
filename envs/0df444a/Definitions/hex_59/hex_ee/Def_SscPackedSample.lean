-- Prove2me | Definitions.hex_59.hex_ee.Def_SscPackedSample
-- name    : SscPackedSample
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:35.213223+00:00
-- url     : https://prove2.me/theorems/59eece16-e0da-530d-8269-0e2369e1de4c
-- title:
--   Weighted child sum of a numerically packed network
-- statement:
--   The active packet layout determines the local rows, the source moment for every tile and exponent, the incoming addresses and the order in which the depth-first traversal adds the resulting contractions.

import Definitions.hex_20.hex_d6.Def_SscTileModes
import Definitions.hex_8a.hex_a8.Def_SscGroupedDeformation
import Definitions.hex_61.hex_d2.Def_SscModeCodes
import Definitions.hex_d6.hex_39.Def_SscModeEnumeration

namespace Ssc.D1

/-- The data retained from an oriented placement at one active grouping coordinate. -/
structure TileLayout (K : Type) (n a r : ℕ) where
  place : Fin n → K × Fin (2^a)
  symbols : K → Fin r × Fin r
  coord : Fin a

namespace TileLayout

variable {K : Type} {n a r : ℕ} (L : TileLayout K n a r)

abbrev Addresses := Tile K L.coord.val
def endpoints (t : L.Addresses) := tileGroups L.symbols t
def rowSide (e : Fin n) := (L.endpoints (tileAt L.place L.coord.val e)).1
def colSide (e : Fin n) := (L.endpoints (tileAt L.place L.coord.val e)).2
def modeEnds (p : ℕ) (z : L.Addresses × Fin p) := L.endpoints z.1

variable [Fintype K] [DecidableEq K]

def counts (p : ℕ) := modeCounts (L.modeEnds p)
noncomputable def address {p : ℕ} (g h : Fin r) (z : Fin (L.counts p g h)) : L.Addresses × Fin p :=
  modeAddress (L.modeEnds p) ⟨g,h,z⟩
noncomputable def tier {p : ℕ} (g h : Fin r) (z : Fin (L.counts p g h)) : ℕ := (L.address g h z).2.val
noncomputable def order (p : ℕ) : Fin (Fintype.card (L.Addresses × Fin p)) ≃ Σ g, Incoming (L.counts p) g :=
  (Fintype.equivFin (L.Addresses × Fin p)).symm.trans (modeAddress (L.modeEnds p)).symm

variable {R : Type} [CommRing R]

def localTerm (W : Fin n → Fin n → R) (g : Fin r) (i : Fin (portsIn L.rowSide g).card)
    (code : Fin (localSize L.rowSide L.colSide g)) : R :=
  ∑ j, if L.colSide j=g then W (groupedPosition L.rowSide ⟨g,i⟩) j*columnValue L.rowSide L.colSide g code j else 0

noncomputable def sources (p : ℕ) : SourceForms (R:=R) (localSize L.rowSide L.colSide) (L.counts p) :=
  fun g h j code => let mode := L.address g h j
    tileMoment L.place L.coord.val mode.1 mode.2.val (columnValue L.rowSide L.colSide h code)

noncomputable def coefficients {p : ℕ} (Q : Fin n → L.Addresses → ℕ → R)
    (g : Fin r) (i : Fin (portsIn L.rowSide g).card) (v : Incoming (L.counts p) g) : R :=
  let mode := L.address g v.1 v.2
  Q (groupedPosition L.rowSide ⟨g,i⟩) mode.1 mode.2.val

/-- Evaluate the finite weighted sum of group contractions using depth-first mode enumeration. -/
noncomputable def childSum (p : ℕ) (W : Fin n → Fin n → R) (Q : Fin n → L.Addresses → ℕ → R)
    (retained : ∀ g, Fin (localSize L.rowSide L.colSide g) → R) : R :=
  let P := groupedRows (fun g => (portsIn L.rowSide g).card) retained
    (groupedRead L.rowSide L.colSide) (L.localTerm W) (L.coefficients (p:=p) Q)
  let modes := L.order p
  visitExponents (fun acc xs =>
    let code := readModeWord p modes xs
    acc+(2:R)^(codeWeight (fun g h z => L.tier g h z+1) code)*Finset.univ.prod (codedChild P (L.sources p) code))
    (List.ofFn (fun i => L.tier (modes i).1 (modes i).2.1 (modes i).2.2)) (p-1) [] 0

end TileLayout
end Ssc.D1


