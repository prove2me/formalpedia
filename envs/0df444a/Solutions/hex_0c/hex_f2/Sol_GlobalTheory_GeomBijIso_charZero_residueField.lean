-- Prove2me | solution 1 for GlobalTheory.GeomBijIso.charZero_residueField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:54:28.934309+00:00
-- url     : https://prove2.me/submissions/172a6d4e-6c99-4f6c-90e6-b85f12c6ba3c

import Mathlib
import Definitions.hex_ce.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegrallyClosedInFractionFieldPowerSeries
import Definitions.hex_d7.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenIsoOfBijectiveGeom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open GlobalTheory GlobalTheory.GeomBijIso
namespace GlobalTheory.GeomBijIso
theorem _root_.solution {K : Type} [Field K] [CharZero K] {T : Scheme.{0}}
    (q : T ⟶ Spec (.of K)) (t : T) : CharZero (T.residueField t) := by
  let φ : CommRingCat.of K ⟶ T.residueField t :=
    (Scheme.ΓSpecIso (.of K)).inv ≫ q.appTop ≫ T.presheaf.germ ⊤ t trivial ≫ T.residue t
  exact charZero_of_injective_ringHom (f := φ.hom) φ.hom.injective
end GlobalTheory.GeomBijIso
