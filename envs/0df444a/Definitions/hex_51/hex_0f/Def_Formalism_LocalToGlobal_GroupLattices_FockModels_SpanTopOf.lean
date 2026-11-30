-- Prove2me | Definitions.hex_51.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SpanTopOf
-- name    : Formalism_LocalToGlobal_GroupLattices_FockModels_SpanTopOf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:19:15.698787+00:00
-- url     : https://prove2.me/theorems/510f6054-ae57-5705-a6e0-8de758981145
-- title:
--   Span Top Of
-- statement:
--   Definitions and structural lemmas for Span Top Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/SpanTopOf.lean

import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SwRowGenMonomial
import Definitions.hex_e4.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_ElementaryDivisorBasis
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Theorems.hex_94.hex_08.Thm_Formalism_GradedWeylDivisibility_hwMem
import Theorems.hex_48.hex_a4.Thm_Formalism_GradedWeylDivisibility_rowDivStable
import Theorems.hex_9e.hex_1d.Thm_Formalism_L2_G_Model_DL_apply
import Theorems.hex_41.hex_66.Thm_Formalism_L2_G_Model_sw_Dop_rowDiv
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
section Rep
variable (K : Type) [Field K] (k : ℕ) (ν : Fin k → ℕ)
abbrev PK := MvPolynomial (Fin k × Fin k) K
abbrev VK := ↥(dualWeyl K k k ν)
def EV : GLOps k K (VK K k ν) := fun a b =>
  (DL K a b).restrict (fun x hx => by
    rw [DL_apply, sw_Dop_rowDiv]; exact rowDivStable K k k ν a b 1 x hx)
variable {K k ν}
def Rel (u : Module.End K (VK K k ν)) (U : Module.End K (PK K k)) : Prop :=
  ∀ x : VK K k ν, ((u x : VK K k ν) : PK K k) = U x
variable (K k ν)
def hwV (hν : Antitone ν) : VK K k ν := ⟨hw K le_rfl ν, hwMem K k k le_rfl ν hν⟩
variable {K k ν}
end Rep
end Formalism.L2.G.Model


