-- Prove2me | Definitions.hex_51.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_KernelLocalization_RangeOfBd
-- name    : Development_EtaleCohomology_EtaleSheaves_KernelLocalization_RangeOfBd
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:30:44.202856+00:00
-- url     : https://prove2.me/theorems/51abfaef-874c-5fbd-8534-2247029a457e
-- title:
--   Range Of Bd
-- statement:
--   Definitions and structural lemmas for Range Of Bd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KernelLocalization/RangeOfBd.lean

import Definitions.hex_85.hex_30.Def_Development_EtaleCohomology_EtaleSheaves_LeafGhostCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC CochainComplex CochainComplex.HomComplex LateralTheory.E.LeafGhostCut
namespace LateralTheory.E.KernelLocalization
variable (R : Type) [CommRing R] (F : Shv R)
def bd {U E : Spc} (f : U ⟶ E) (m n : ℤ) (h : 1 + m = n) : H R U F m →+ Hrel R f F n :=
  HK.pre R (mappingCone.fst ((chains R).map f)) F m n h
end LateralTheory.E.KernelLocalization


