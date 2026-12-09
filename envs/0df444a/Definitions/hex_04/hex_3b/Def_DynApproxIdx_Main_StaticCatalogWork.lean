-- Prove2me | Definitions.hex_04.hex_3b.Def_DynApproxIdx_Main_StaticCatalogWork
-- name    : DynApproxIdx_Main_StaticCatalogWork
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:56:09.389529+00:00
-- url     : https://prove2.me/theorems/043bfbb1-cbdc-5c48-8c75-d36a5042d429
-- title:
--   Static edit and Hamming catalog constructors with ranked storage bounds
-- statement:
--   In the entire concrete prepared edit or Hamming index, the number of coordinates owned by an identifier is exactly its multiplicity in the actual catalog lists. That number times k! is at most its input multiplicity times 196^k L^k whenever L bounds k and the binary dictionary rank. The bound is uniform over the allowed query length.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2 and Corollary 6.10, static memory and deletion cost.

import Definitions.hex_07.hex_0d.Def_DynApproxIdx_Main_PreparedStorageWork
import Definitions.hex_f2.hex_2d.Def_DynApproxIdx_Main_ErrataRankBudget
namespace DynApproxIdx.Main.StaticCatalogWork
open ErrataBuckets ErrataRankCharge StaticCatalogs SubstitutionCoordinates
def catalogBound : ℕ → ℕ → ℕ
  | 0,_ => 1
  | k+1,j => 1+48*reserve (catalogBound k) (j+3)
def prepareFor (substitutions : Bool) := if substitutions then prepareH else prepare
def layerFor (substitutions : Bool) := if substitutions then prepareLayerH else prepareLayer
end DynApproxIdx.Main.StaticCatalogWork


