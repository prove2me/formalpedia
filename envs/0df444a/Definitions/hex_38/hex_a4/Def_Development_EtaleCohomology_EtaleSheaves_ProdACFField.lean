-- Prove2me | Definitions.hex_38.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_ProdACFField
-- name    : Development_EtaleCohomology_EtaleSheaves_ProdACFField
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:53:59.844479+00:00
-- url     : https://prove2.me/theorems/38a4e8c6-a10e-5d88-b202-bc22cdca4763
-- title:
--   Prod ACFField
-- statement:
--   Definitions and structural lemmas for Prod ACFField, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProdACFField.lean

import Definitions.hex_58.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_BuildCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CoverCut LateralTheory.E.BuildCut
namespace LateralTheory.E.PtsPf
attribute [local instance] PrimeSpectrum.isPrime
abbrev WA (R : CommRingCat.{0}) : Type :=
  ∀ p : PrimeSpectrum R, AlgebraicClosure p.asIdeal.ResidueField
def phiA (R : CommRingCat.{0}) : R →+* WA R :=
  RingHom.pi fun p => (algebraMap p.asIdeal.ResidueField (AlgebraicClosure p.asIdeal.ResidueField)).comp
    (algebraMap R p.asIdeal.ResidueField)
end LateralTheory.E.PtsPf


