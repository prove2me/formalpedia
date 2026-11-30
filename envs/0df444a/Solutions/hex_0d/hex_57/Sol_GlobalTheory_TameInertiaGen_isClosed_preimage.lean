-- Prove2me | solution 1 for GlobalTheory.TameInertiaGen.isClosed_preimage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:13:10.171472+00:00
-- url     : https://prove2.me/submissions/b1335e67-1c16-431e-9218-771a1e59cf7d

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Theorems.hex_69.hex_b6.Thm_ReciprocityTheory_Gal_isClosed_setOf_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open GlobalTheory GlobalTheory.TameInertiaGen
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
namespace GlobalTheory.TameInertiaGen
theorem _root_.solution [IsAlgClosure E Ω] (A : ValuationSubring Ω) {r : Ωˣ} {N p : ℕ} (hN : N ≠ 0)
    (hr : (r : Ω) ^ N = p) (s : Set (Ωˣ ⧸ A.principalUnitGroup)) :
    IsClosed (tameChar (E := E) A hN hr ⁻¹' s) := by
  have h := (isClosed_setOf_apply (F := E) (r : Ω)
    (fun t => ∃ u : Ωˣ, (u : Ω) = t / r ∧ QuotientGroup.mk u ∈ s)).preimage
      (continuous_subtype_val (p := fun σ : G E Ω => σ ∈ Ine (F := E) A))
  convert h using 1
  ext σ
  constructor
  · intro h
    exact ⟨cob σ.1 r, coe_cob _ _, h⟩
  · rintro ⟨u, hu, h⟩
    have : u = cob σ.1 r := Units.ext (hu.trans (coe_cob _ _).symm)
    subst this
    exact h
end GlobalTheory.TameInertiaGen
