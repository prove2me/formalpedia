-- Prove2me | Definitions.hex_e4.hex_60.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision_ExcisionOfCokernel
-- name    : Development_EtaleCohomology_EtaleSheaves_ConeExcision_ExcisionOfCokernel
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T21:07:46.987109+00:00
-- url     : https://prove2.me/theorems/e4600f4a-8ffd-5307-8848-64da2f56433b
-- title:
--   Excision Of Cokernel
-- statement:
--   Definitions and structural lemmas for Excision Of Cokernel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ConeExcision/ExcisionOfCokernel.lean

import Definitions.hex_ee.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision_ExcisionOfConePush
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
namespace LateralTheory.E.LeafExcPf
def LeafCokIso : Prop := ∀ (R : Type) [CommRing R] {K' L' K L : Cx R}
  (a : K' ⟶ L') (u : K' ⟶ K) (v : L' ⟶ L) (b : K ⟶ L) (w : a ≫ v = u ≫ b),
  (∀ n, IsPushout (a.f n) (u.f n) (v.f n) (b.f n)) → IsIso (cokernel.map a b u v w)
end LateralTheory.E.LeafExcPf


