-- Prove2me | Definitions.hex_68.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_SpecLimPf
-- name    : Development_EtaleCohomology_EtaleSheaves_SpecLimPf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T20:25:41.985139+00:00
-- url     : https://prove2.me/theorems/68aeb933-9a37-55fd-871f-38f2b93d3b36
-- title:
--   Spec Lim Pf
-- statement:
--   Definitions and structural lemmas for Spec Lim Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpecLimPf.lean

import Definitions.hex_0d.hex_11.Def_Development_EtaleCohomology_EtaleSheaves_SpectrumLimits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
namespace LateralTheory.E.SpecLimPf
open LateralTheory.E.LevelsGenPf
def gam {T : Scheme.{0}} {R : Type} [CommRing R] (x : T ⟶ Spec (CommRingCat.of R)) : R →+* Γ(T, ⊤) :=
  ((ΓSpec.adjunction.homEquiv T (op (CommRingCat.of R))).symm x).unop.hom
def uns {T : Scheme.{0}} {R : Type} [CommRing R] (h : R →+* Γ(T, ⊤)) : T ⟶ Spec (CommRingCat.of R) :=
  ΓSpec.adjunction.homEquiv T (op (CommRingCat.of R)) (CommRingCat.ofHom h).op
end LateralTheory.E.SpecLimPf


