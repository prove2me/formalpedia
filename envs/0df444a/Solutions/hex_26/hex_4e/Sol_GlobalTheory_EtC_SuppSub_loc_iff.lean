-- Prove2me | solution 1 for GlobalTheory.EtC.SuppSub.loc_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:17:31.617223+00:00
-- url     : https://prove2.me/submissions/f992f7b2-4bfe-46c0-8838-97f525c3a9b2

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_bb.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSuppSub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.SuppSub
variable {R : Type} [CommRing R] (Z : Scheme.{0} → Prop) (hZ : ∀ (V U : Scheme.{0}) (_ : V ⟶ U), Z U → Z V)
namespace GlobalTheory.EtC.SuppSub
theorem _root_.solution {F : Shv R} {U : Scheme.{0}} (a : Sec F U) :
    (Loc U fun V g => Z V ∨ Sec.res g a = 0) ↔ sv Z hZ a ∈ Scheme.etaleTopology U := by
  constructor
  · rintro ⟨S, hS, h⟩
    exact GrothendieckTopology.superset_covering _ (fun V g hg => h V g hg) hS
  · intro h
    exact ⟨_, h, fun V g hg => hg⟩
end GlobalTheory.EtC.SuppSub
