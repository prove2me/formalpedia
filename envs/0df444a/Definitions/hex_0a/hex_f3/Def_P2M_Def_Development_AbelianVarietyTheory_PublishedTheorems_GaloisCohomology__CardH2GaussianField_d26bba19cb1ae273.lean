-- Prove2me | Definitions.hex_0a.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CardH2GaussianField_d26bba19cb1ae273
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CardH2GaussianField_d26bba19cb1ae273
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:14:29.351526+00:00
-- url     : https://prove2.me/theorems/0af3c69a-4b53-4fd7-bf4f-78e7bdc9f898
-- title:
--   Card H2 Gaussian Field
-- statement:
--   Definitions and structural lemmas for Card H2 Gaussian Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/CardH2GaussianField.lean

import Mathlib
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
namespace GlobalTheory.Published.PoitouTate.Model
abbrev Qi : Type := CyclotomicField 4 ℚ
instance : IsTotallyComplex Qi :=
  haveI : IsCyclotomicExtension {4} ℚ Qi := CyclotomicField.isCyclotomicExtension 4 ℚ
  IsCyclotomicExtension.Rat.isTotallyComplex (n := 4) Qi (by norm_num)
end GlobalTheory.Published.PoitouTate.Model


