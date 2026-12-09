-- Prove2me | Definitions.hex_52.hex_93.Def_DynApproxIdx_Main_IndexedErrataCoordinates
-- name    : DynApproxIdx_Main_IndexedErrataCoordinates
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:15:47.380482+00:00
-- url     : https://prove2.me/theorems/5293807e-31b5-57ac-a1a5-15af8c83e2aa
-- title:
--   Global terminal coordinates and inclusive interval translation
-- statement:
--   Assign terminal copies of each identifier fixed integer coordinates before seeing the pattern. Actual recursive errata queries return integer intervals whose incidences with those coordinates are nonempty exactly for identifiers matching within the edit budget. The number of incidences is exactly the projected output multiplicity, at most 3^k for a unique identifier.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2 and Section 8.1, reduction to two-dimensional terminal ranges.

import Definitions.hex_55.hex_8c.Def_DynApproxIdx_Main_StaticTerminalCatalogs
import Definitions.hex_1d.hex_ad.Def_DynApproxIdx_Main_TwoSidedTerminals
namespace DynApproxIdx.Main.IndexedErrata
open ErrataDivergence ErrataBuckets ErrataQueries StaticCatalogs TerminalPairs

def positions (id : ℕ) : ℕ → List Entry → List ℕ
  | _,[] => []
  | off,e::es =>
    if e.1=id then (off+1) :: positions id (off+1) es else positions id (off+1) es

/-- Assign the same physical interval to every use of a given catalog. -/
def offset (db : List Entry) : List (List Entry) → ℕ
  | [] => 0
  | x::xs => if db=x then 0 else x.length+offset db xs

def window (catalogs : List (List Entry)) (s : Slice) : Window :=
  let a := offset s.catalog catalogs + min s.lo s.catalog.length
  (a+1, a + min (s.hi-s.lo) (s.catalog.length-s.lo))

def coords (k m : ℕ) (db : List Entry) (id : ℕ) :=
  positions id 0 (prepare k m db).flatten

def windows (k m : ℕ) (db : List Entry) (p : Word) :=
  (locate k p db).map (window (prepare k m db))
end DynApproxIdx.Main.IndexedErrata


