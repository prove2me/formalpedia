-- Prove2me | Definitions.hex_f5.hex_71.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNch
-- name    : Formalism_SharpRestriction_InertJacobiLevels_ExtraNch
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T13:48:40.828049+00:00
-- url     : https://prove2.me/theorems/f5714436-4f2a-5e45-941d-e9352e846ac7
-- title:
--   Extra Nch
-- statement:
--   Definitions and structural lemmas for Extra Nch, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraNch.lean

import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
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
namespace Formalism.MainNotions.Inhab
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
structure NChEmb (D : D7) where
  twI : D.what₂.places.Pl → D.ntw.Tw
  twI_l : ∀ w, D.ntw.l (twI w) = D.what₂.places.resChar w
  sd : D.what₂.places.Pl → Bool
  embW : ∀ w, D.what₂.LL →+* FractionRing (D.ntw.Ok (twI w) 1)
  embW_w : ∀ w (x : D.what₂.LL), 0 ≤ D.what₂.places.val w x ↔
    embW w x ∈ (algebraMap (D.ntw.Ok (twI w) 1) (FractionRing (D.ntw.Ok (twI w) 1))).range
set_option synthInstance.maxHeartbeats 400000 in

def nchZero (D : D7) [∀ μ j, Subsingleton (D.what₂.MtL μ j)]
    [∀ i j b k Q ψ, Subsingleton (D.nexp.MtV i j b k Q ψ)] (N : NChEmb D) : NChoice D :=
  NChoice.ofOk D N.twI N.twI_l N.sd (fun _ => ∅) (fun _ => 1) (fun _ => 1) N.embW N.embW_w (fun _ _ => 0)
    (fun w j _ _ _ b => by
      have : IsEmpty (Module.Free.ChooseBasisIndex D.what₂.LL (D.what₂.MtL (D.what₂.muTw w) j)) :=
        ⟨fun i => b.ne_zero i (Subsingleton.elim _ _)⟩
      exact ⟨linearIndependent_empty_type, Subsingleton.elim _ _⟩)
    (fun _ _ _ _ _ => Subsingleton.elim _ _)
end Formalism.MainNotions.Inhab
end


