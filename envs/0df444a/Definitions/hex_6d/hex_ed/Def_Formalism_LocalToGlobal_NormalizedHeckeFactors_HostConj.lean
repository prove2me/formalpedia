-- Prove2me | Definitions.hex_6d.hex_ed.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_HostConj
-- name    : Formalism_LocalToGlobal_NormalizedHeckeFactors_HostConj
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:19:32.876627+00:00
-- url     : https://prove2.me/theorems/6ded00e0-41be-5cbc-8ea8-65a738b7f63d
-- title:
--   Host Conj
-- statement:
--   Definitions and structural lemmas for Host Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/HostConj.lean

import Definitions.hex_d6.hex_6b.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverMain
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_80.hex_36.Thm_Formalism_FrobeniusOrbits_eq_conjE_iff
import Theorems.hex_43.hex_f8.Thm_Formalism_FrobeniusOrbits_isConj_iff_galE
import Theorems.hex_45.hex_fb.Thm_Formalism_HC_HostAx_eq_conjE_iff
import Theorems.hex_28.hex_cc.Thm_Formalism_HC_HostAx_isConj_iff_galE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField
namespace Formalism.L2
theorem hostConj_eq_restrict (D : D7) :
    D.host.conj = (IsCMField.complexConj D.host.E).restrictScalars ℚ := by
  symm
  refine (D.host.toHostAx.eq_conjE_iff _).mpr ?_
  let φ : D.host.E →+* ℂ := Classical.choice inferInstance
  exact (D.host.isConj_iff_galE φ _).mp
    (fun x => IsCMField.complexEmbedding_complexConj D.host.E φ x)
theorem hostConj_eq_complexConj (D : D7) :
    ∀ z : D.host.E, D.host.conj z = IsCMField.complexConj D.host.E z := by
  intro z
  rw [hostConj_eq_restrict D]
  rfl
example (D : D7) (z : D.host.E) :
    letI : IsCMField D.host.E := hostCM D.host
    D.host.conj z = IsCMField.complexConj D.host.E z :=
  hostConj_eq_complexConj D z
example (K : Type) [Field K] [NumberField K] (i₁ i₂ : IsCMField K) : i₁ = i₂ := rfl
end Formalism.L2


