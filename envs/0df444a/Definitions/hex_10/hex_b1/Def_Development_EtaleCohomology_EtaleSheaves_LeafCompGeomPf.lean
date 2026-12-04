-- Prove2me | Definitions.hex_10.hex_b1.Def_Development_EtaleCohomology_EtaleSheaves_LeafCompGeomPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafCompGeomPf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T06:17:40.449508+00:00
-- url     : https://prove2.me/theorems/10b1fa32-1827-5614-b507-a153afbf35af
-- title:
--   Leaf Comp Geom Pf
-- statement:
--   Definitions and structural lemmas for Leaf Comp Geom Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCompGeomPf.lean

import Definitions.hex_d2.hex_3e.Def_Development_EtaleCohomology_EtaleSheaves_LeafCompPf
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Topology TopologicalSpace
namespace LateralTheory.E.E4.GeomPf
def splitIso {n : ℕ} (Z : Fin (n + 1) → Scheme.{0}) :
    (∐ Z : Scheme.{0}) ≅ (Z 0 ⨿ ∐ fun i : Fin n => Z i.succ) :=
  (colimit.isColimit _).coconePointUniqueUpToIso
      (extendCofanIsColimit Z (colimit.isColimit (Discrete.functor fun i : Fin n => Z i.succ))
        (coprodIsCoprod _ _))
end LateralTheory.E.E4.GeomPf
namespace LateralTheory.E.E4
open Topology TopologicalSpace
end LateralTheory.E.E4


