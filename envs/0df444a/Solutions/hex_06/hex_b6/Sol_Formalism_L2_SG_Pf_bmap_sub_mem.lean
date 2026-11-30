-- Prove2me | solution 1 for Formalism.L2.SG.Pf.bmap_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:00:04.84284+00:00
-- url     : https://prove2.me/submissions/8a0719dc-8e71-4d72-9564-6a003c22305d

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (e f : Fin r → S.V)
variable {e f}
variable (hee : ∀ a b, S.hT (e a) (e b) = 0) (hff : ∀ a b, S.hT (f a) (f b) = 0)
  (hef : ∀ a b, S.hT (e a) (f b) = if a = b then 1 else 0)
include hee
namespace Formalism.L2.SG.Pf
theorem _root_.solution (δ : S.V ≃ₗ[E] S.V) (hδ : δ ∈ Formalism.HermitianLatticesTheory.isom S.hT)
    (hX : ∀ x ∈ Submodule.span E (Set.range e), δ x ∈ Submodule.span E (Set.range e))
    (hX' : ∀ x ∈ Submodule.span E (Set.range e), δ.symm x ∈ Submodule.span E (Set.range e))
    (hef : ∀ a b, S.hT (e a) (f b) = if a = b then 1 else 0)
    (x : S.V) (hx : ∀ a, S.hT (e a) x = 0) :
    δ x - bmap e f δ x ∈ Submodule.span E (Set.range e) := by
  have h1 := pj_sub_mem (f := f) x hx
  have h2 := pj_sub_mem (f := f) (δ (pj e f x)) (perpX_map δ hδ hX' _ (fun a => hT_e_pj hee hef x a))
  have h3 : δ (pj e f x - x) ∈ Submodule.span E (Set.range e) := hX _ h1
  have : δ x - bmap e f δ x = (pj e f x - x) - (pj e f (δ (pj e f x)) - δ (pj e f x)) - δ (pj e f x - x) := by
    rw [bmap_apply, map_sub]; abel
  rw [this]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ h1 h2) h3
end Formalism.L2.SG.Pf
