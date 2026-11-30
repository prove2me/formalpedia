-- Prove2me | Definitions.hex_fb.hex_48.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGuard
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_TwGuard
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T06:11:12.234859+00:00
-- url     : https://prove2.me/theorems/fb48b4dc-477f-4305-9241-5f85a5d2f2ad
-- title:
--   Tw Guard
-- statement:
--   Definitions and structural lemmas for Tw Guard, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/TwGuard.lean

import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions
open NumberField IsDedekindDomain Formalism.BasicNotions
def PlaceLiesOver (D : D7) (w' : D.what₂.places.Pl) (v : HeightOneSpectrum (𝓞 D.LL0)) : Prop :=
  ∀ x : 𝓞 D.LL0, 0 < D.what₂.places.val w' ((x : D.LL0) : D.what₂.LL) ↔ x ∈ v.asIdeal
def SetAt (D : D7) (i : D.ntw.Tw) (v : HeightOneSpectrum (𝓞 D.LL0)) : Prop :=
  ∀ x : 𝓞 D.LL0, (∃ y ∈ IsLocalRing.maximalIdeal (D.ntw.O0 i),
      algebraMap (D.ntw.O0 i) (FractionRing (D.ntw.O0 i)) y = D.ntw.emb0 i (x : D.LL0)) ↔ x ∈ v.asIdeal
abbrev integersBaseMap (D : D7) : 𝓞 D.LL0 →+* 𝓞 D.what₂.LL := RingOfIntegers.mapRingHom D.LL0.val.toRingHom
end Formalism.MainNotions
end


