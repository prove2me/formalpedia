-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.thick_iff_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:09:05.681922+00:00
-- url     : https://prove2.me/submissions/42e5d138-3903-4221-9b69-d4efbd013b81

import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
import Theorems.hex_75.hex_2f.Thm_Formalism_MainNotions_Inhab_val_dig_add
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
attribute [instance] FieldData.fld FieldData.nf
namespace Formalism.MainNotions.Inhab
theorem _root_.solution {D D' : D7} (he : D.R.toFrame = D'.R.toFrame) (hT2 : D.host.T2 = D'.host.T2)
    (hu0 : D.host.u0.val = D'.host.u0.val) (t : G.HH D) (t' : G.HH D') (ht : t.val = t'.val) :
    G.IsThickPl D (true, t) ↔ G.IsThickPl D' (true, t') := by
  have key : ∀ (E E' : D7), E.R.toFrame = E'.R.toFrame → E.host.T2 = E'.host.T2 → E.host.u0.val = E'.host.u0.val →
      ∀ (t : G.HH E) (t' : G.HH E'), t.val = t'.val → G.IsThickPl E (true, t) → G.IsThickPl E' (true, t') := by
    intro E E' he hT2 hu0 t t' ht h
    obtain ⟨-, h⟩ := h
    obtain ⟨s, hs, hst⟩ := Finset.mem_image.1 h
    refine ⟨rfl, Finset.mem_image.2 ⟨s, hT2 ▸ hs, ?_⟩⟩
    apply Formalism.HC.Frame.A.val_injective
    have h1 : (E.R.dig s + E.host.u0).val = t.val := congrArg Formalism.HC.Frame.A.val hst
    rw [← ht, ← h1]
    exact val_dig_add he.symm s _ _ hu0.symm
  exact ⟨key D D' he hT2 hu0 t t' ht, key D' D he.symm hT2.symm hu0.symm t' t ht.symm⟩
end Formalism.MainNotions.Inhab
