-- Prove2me | solution 1 for GlobalTheory.ColFilt.restr_v
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:09:28.702126+00:00
-- url     : https://prove2.me/submissions/be8a4c0d-23e9-4ca9-b493-94161368900f

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.ColFilt
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {K : CochainComplex C ℤ} {Col : ℤ → CochainComplex C ℤ} (ι : ∀ p k t, p + k = t → ((Col p).X k ⟶ K.X t))
  (I : CochainComplex C ℤ)
namespace GlobalTheory.ColFilt
theorem _root_.solution (p n m : ℤ) (h : n + p = m) (α : Cochain K I n) (k t q : ℤ) (ht : p + k = t) (hq : k + m = q)
    (hq' : t + n = q) : (restr ι I p n m h α).v k q hq = ι p k t ht ≫ α.v t q hq' := by
  subst ht; rfl
end GlobalTheory.ColFilt
