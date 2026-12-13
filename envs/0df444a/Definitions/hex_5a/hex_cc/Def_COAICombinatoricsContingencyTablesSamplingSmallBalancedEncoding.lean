-- Prove2me | Definitions.hex_5a.hex_cc.Def_COAICombinatoricsContingencyTablesSamplingSmallBalancedEncoding
-- name    : COAICombinatoricsContingencyTablesSamplingSmallBalancedEncoding
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T04:56:44.847981+00:00
-- url     : https://prove2.me/theorems/5acc60b9-e635-56fd-9adf-1d5ffee66e6a
-- title:
--   Contingency COAICombinatoricsContingencyTablesSamplingSmallBalancedEncoding
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap).

import Definitions.hex_60.hex_1c.Def_COAICombinatoricsContingencyTablesSamplingSmallRepairWords
import Definitions.hex_4f.hex_f2.Def_COAICombinatoricsContingencyTablesTransportRawSmallChoiceProperties

namespace OAI

/-! # Every bounded balanced small profile has its literal word encoding -/

namespace ContingencyTables.SmallGraphProfiles

open scoped Classical
open SmallContextCoordinates SmallContextFibres PhysicalCompletionFibres FirstPaperProfiles
open SmallContextEnumeration RowMajorEnumeration

universe u

variable {I J : Type u} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

noncomputable def balancedChoices (small : I → J → Bool) (B : I → J → ℕ) (U : ℕ)
    (hB : ∀ i j,small i j=true → B i j=U) (z : BoundedProfile small B) :
    Cells small → Fin (U+1) := fun a =>
  ⟨(z (a,false)).val,(z (a,false)).isLt.trans_le (by rw [hB _ _ a.property])⟩

omit [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J] in
lemma balancedChoices_profile (small : I → J → Bool) (B : I → J → ℕ) (U : ℕ)
    (hB : ∀ i j,small i j=true → B i j=U) (z : BoundedProfile small B)
    (hz : Balanced small B (naturalProfile z)) :
    rawChoice small U (balancedChoices small B U hB z)=naturalProfile z := by
  funext p
  rcases p with ⟨a,b⟩
  cases b
  · rfl
  · have h := hz a.val.1 a.val.2
    have heta : (⟨(a.val.1,a.val.2),a.property⟩ : Cells small)=a := Subtype.ext (Prod.eta a.val)
    simp only [smallView,smallQ,a.property,dif_pos] at h
    rw [heta] at h
    dsimp only [naturalProfile] at h
    have hy := (z (a,true)).isLt
    have hb := hB _ _ a.property
    change U-(z (a,false)).val=(z (a,true)).val
    change (z (a,true)).val < B a.val.1 a.val.2+1 at hy
    omega

noncomputable def balancedWord (small : I → J → Bool) (B : I → J → ℕ) (U : ℕ)
    (hB : ∀ i j,small i j=true → B i j=U) (z : BoundedProfile small B) :
    Fin (Fintype.card (Cells small)) → Fin (U+1) :=
  (wordChoices small U).symm (balancedChoices small B U hB z)

lemma balancedWord_profile (small : I → J → Bool) (B : I → J → ℕ) (U : ℕ)
    (hB : ∀ i j,small i j=true → B i j=U) (z : BoundedProfile small B)
    (hz : Balanced small B (naturalProfile z)) :
    rawChoice small U (wordChoices small U (balancedWord small B U hB z))=naturalProfile z := by
  unfold balancedWord
  rw [Equiv.apply_symm_apply]
  exact balancedChoices_profile small B U hB z hz

end ContingencyTables.SmallGraphProfiles

end OAI


