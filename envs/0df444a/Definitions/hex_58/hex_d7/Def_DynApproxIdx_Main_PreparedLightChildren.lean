-- Prove2me | Definitions.hex_58.hex_d7.Def_DynApproxIdx_Main_PreparedLightChildren
-- name    : DynApproxIdx_Main_PreparedLightChildren
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:50:14.078858+00:00
-- url     : https://prove2.me/theorems/58d7880c-bb16-5e1a-91f7-3f718df6d5ad
-- title:
--   Query-independent family construction for both static errata indexes
-- statement:
--   Every unchanged-budget child the offline builder enumerates contains at most half the original dictionary entries. For every nonempty such child there is a concrete query for which the forward edit search takes exactly that child. The result holds for the full static edit and Hamming families, including dictionaries no given workload happened to query.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, construction and space.

import Definitions.hex_61.hex_45.Def_DynApproxIdx_Main_StaticBucketStorage
import Definitions.hex_4a.hex_60.Def_DynApproxIdx_Main_SubstitutionCoordinates
namespace DynApproxIdx.Main.PreparedLightChildren
open ErrataDivergence BatchedErrata StaticCatalogs SubstitutionCoordinates
/-- The nonterminal construction seen by the two static indexes. -/
def familyFor (substitutions : Bool) :=
  if substitutions then familyH else family
end DynApproxIdx.Main.PreparedLightChildren


