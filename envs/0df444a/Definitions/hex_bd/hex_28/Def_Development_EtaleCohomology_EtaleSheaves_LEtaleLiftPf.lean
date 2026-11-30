-- Prove2me | Definitions.hex_bd.hex_28.Def_Development_EtaleCohomology_EtaleSheaves_LEtaleLiftPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LEtaleLiftPf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:58:36.537135+00:00
-- url     : https://prove2.me/theorems/bd289c01-70c7-54b4-8bd5-832c55493d90
-- title:
--   LEtale Lift Pf
-- statement:
--   Definitions and structural lemmas for LEtale Lift Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LEtaleLiftPf.lean

import Definitions.hex_1e.hex_d3.Def_Development_EtaleCohomology_EtaleSheaves_LFactorPf
import Definitions.hex_56.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsDiscreteValuationRingOfMaximalIdealEqSpa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace LateralTheory.E.LEtaleLiftPf
def LChart : Prop := ∀ (A : Type) [CommRing A] (I : Ideal A) [HenselianRing A I] (A' : Type) [CommRing A']
  [Algebra A A'] [Algebra.Etale A A'] (φ : A' →ₐ[A] A ⧸ I),
  ∃ g : A', IsUnit (φ g) ∧ Algebra.IsStandardEtale A (Localization.Away g)
end LateralTheory.E.LEtaleLiftPf


