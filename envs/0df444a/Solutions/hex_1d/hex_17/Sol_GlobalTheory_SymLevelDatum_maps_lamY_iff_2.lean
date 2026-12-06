-- Prove2me | solution 2 for GlobalTheory.SymLevelDatum.maps_lamY_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T23:25:08.873919+00:00
-- url     : https://prove2.me/submissions/88b846b1-d61d-49d8-a9bb-6b2ba9f537cb

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_35.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOne
import Definitions.hex_c4.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricLevelTypePrimeDatumLocallySmall
import Theorems.hex_44.hex_36.Thm_GlobalTheory_SymLevelDatum_maps_iff
import Theorems.hex_d8.hex_3f.Thm_GlobalTheory_SymLevelDatum_fIdx_lt
import Theorems.hex_0f.hex_6b.Thm_GlobalTheory_SymLevelDatum_fIdx_fPos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
open GlobalTheory
open GlobalTheory.SymLevelDatum
open Formalism.L2.Col.Loc Formalism.L2.Col.LocE GlobalTheory.RowTypeInv
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
namespace GlobalTheory.SymLevelDatum
theorem _root_.solution (hq : q ≠ 0) {k c' n' c n : ℕ} (hk' : k ≤ n') (hk : k ≤ n) (ex' ex : ℕ → ℕ)
    (x : HomE E (n' + c') (n + c)) :
    (∀ y ∈ lamY P q n' c' ex', x y ∈ lamY P q n c ex) ↔
      ∀ p p', p < n + c → p' < n' + c' → IntAt P (entB q k c' n' c n ex' ex x p p') := by
  unfold lamY
  rw [maps_iff P q hq]
  constructor
  · intro h p p' hp hp'
    have := h ⟨_, fIdx_lt hk hp⟩ ⟨_, fIdx_lt hk' hp'⟩
    unfold entB atN
    rw [dif_pos (fIdx_lt hk hp)]
    exact this
  · intro h l l'
    have := h _ _ (fIdx_fPos hk l.2).1 (fIdx_fPos hk' l'.2).1
    unfold entB atN at this
    rw [(fIdx_fPos hk l.2).2, (fIdx_fPos hk' l'.2).2, dif_pos l.2] at this
    exact this
end GlobalTheory.SymLevelDatum
