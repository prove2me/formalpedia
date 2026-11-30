-- Prove2me | Definitions.hex_f7.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HomAddMulOfUnitSection
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_HomAddMulOfUnitSection
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:15:18.465717+00:00
-- url     : https://prove2.me/theorems/f71ededf-9653-506d-914a-b2023aa995cd
-- title:
--   Hom Add Mul Of Unit Section
-- statement:
--   Definitions and structural lemmas for Hom Add Mul Of Unit Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HomAddMulOfUnitSection.lean

import Mathlib
import Definitions.hex_2f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerRingInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.LieEx.ModSrc
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.LieEx GlobalTheory.CompanionTheory.Ar.BT.Tan
variable {S : Scheme.{0}} {R : Type} [CommRing R] (x : Spec (CommRingCat.of R) ⟶ S)
  {P V : Type} [AddCommGroup P] [Module R P] [Module Rᵐᵒᵖ P] [IsCentralScalar R P]
  [AddCommGroup V] [Module R V] [Module Rᵐᵒᵖ V] [IsCentralScalar R V]
end GlobalTheory.CompanionTheory.Ar.LieEx.ModSrc


