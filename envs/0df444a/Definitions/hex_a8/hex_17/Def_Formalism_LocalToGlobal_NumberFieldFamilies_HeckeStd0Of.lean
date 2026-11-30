-- Prove2me | Definitions.hex_a8.hex_17.Def_Formalism_LocalToGlobal_NumberFieldFamilies_HeckeStd0Of
-- name    : Formalism_LocalToGlobal_NumberFieldFamilies_HeckeStd0Of
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:33:57.546213+00:00
-- url     : https://prove2.me/theorems/a817bc70-43dc-557b-99e8-0351f634403d
-- title:
--   Hecke Std0 Of
-- statement:
--   Definitions and structural lemmas for Hecke Std0 Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/HeckeStd0Of.lean

import Definitions.hex_8e.hex_d4.Def_Formalism_LocalToGlobal_NumberFieldFamilies_IsLocalizedOfSpan
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Module Polynomial
namespace Formalism.L2.Fam.NPC.LatticeFinitenessFree
open Formalism.L2.Fam.NPC
set_option synthInstance.maxHeartbeats 400000
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (B : LocBase0 H what₂)
def latJ (j : ℕ) (w : what₂.places.Pl) : Set (what₂.MtL (what₂.muTw w) j) :=
  {x | what₂.jMt (what₂.muTw w) j x ∈ (what₂.MtLat (what₂.muTw w) j).gen}
def HeckeCommL : Prop := ∀ j w, 1 ≤ j → j ≤ R.m → ∀ v k v' k', GenAt0 H (what₂.places.resChar w) (B.Qw w) v k →
  GenAt0 H (what₂.places.resChar w) (B.Qw w) v' k' → Commute (B.hL j w v k) (B.hL j w v' k')
def HeckeInt : Prop := ∀ j w, 1 ≤ j → j ≤ R.m → ∀ v k, GenAt0 H (what₂.places.resChar w) (B.Qw w) v k → ∀ x ∈ latJ j w,
  ∃ (F : Finset (what₂.MtL (what₂.muTw w) j)) (c : what₂.MtL (what₂.muTw w) j → what₂.LL), (↑F ⊆ latJ j w) ∧
    (∀ y ∈ F, 0 ≤ what₂.places.val w (c y)) ∧ B.hL j w v k x = ∑ y ∈ F, c y • y
variable {B}
def latN (j : ℕ) (w : what₂.places.Pl) : Submodule (B.Oc j w) (B.V j w) := Submodule.span (B.Oc j w) (B.iV j w '' latJ j w)
end Formalism.L2.Fam.NPC.LatticeFinitenessFree


