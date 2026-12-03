-- Prove2me | Definitions.hex_72.hex_51.Def_GroundTheory_PAdicHodge_FontaineWintenberger
-- name    : GroundTheory_PAdicHodge_FontaineWintenberger
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T05:38:00.603784+00:00
-- url     : https://prove2.me/theorems/725168e0-ee33-5ee5-b105-d1b63ec8c4a9
-- title:
--   Fontaine Wintenberger
-- statement:
--   Definitions and structural lemmas for Fontaine Wintenberger, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FontaineWintenberger.lean

import Mathlib
import Definitions.hex_31.hex_5e.Def_GroundTheory_PAdicHodge_FWGalois
import Definitions.hex_5c.hex_fc.Def_GroundTheory_PAdicHodge_FWCharP
import Theorems.hex_20.hex_7e.Thm_GroundTheory_PAdicHodge_isPerfectoidField_of_isAlgClosed_of_normedAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
variable (F E : Type*) [Field F] [Field E] [Algebra F E] [IsAlgClosed E] in

def absoluteGaloisGroupEquivAlgebraicClosure :
    Field.absoluteGaloisGroup F ≃ₜ* (algebraicClosure F E ≃ₐ[F] algebraicClosure F E) :=
  autCongrHomeomorph (IsAlgClosure.equiv F (AlgebraicClosure F) (algebraicClosure F E))
section InC
variable {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [NontriviallyNormedField C] [IsUltrametricDist C] [NormedAlgebra K C] [IsAlgClosed C]
variable {p : ℕ} [Fact p.Prime] [IsPerfectoidField K p] [IsPerfectoidField C p]
local notation "K♭" => Tilt K NormedField.valuation (normInteger K) normInteger_integers p
local notation "C♭" => Tilt C NormedField.valuation (normInteger C) normInteger_integers p
local notation "Ω" => algebraicClosure K C
local notation "Ω♭" => algebraicClosure K♭ C♭
variable (K C p) in

def galoisTiltEquiv : (Ω ≃ₐ[K] Ω) ≃ₜ* (Ω♭ ≃ₐ[K♭] Ω♭) :=
  (untiltGalHomeomorph K C p).symm
end InC
section Absolute
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [Fact p.Prime] [IsPerfectoidField K p]
local notation "K♭" => Tilt K NormedField.valuation (normInteger K) normInteger_integers p
variable (K p) in

def absoluteGaloisGroupTiltEquiv [CharZero K] :
    Field.absoluteGaloisGroup K ≃ₜ* Field.absoluteGaloisGroup K♭ :=
  haveI := IsPerfectoidField.completeSpace (K := K) p
  haveI : IsPerfectoidField (CompletedAlgClosure K) p :=
    isPerfectoidField_of_isAlgClosed_of_normedAlgebra K (CompletedAlgClosure K) p
  (absoluteGaloisGroupEquivAlgebraicClosure K (CompletedAlgClosure K)).trans
    ((galoisTiltEquiv K (CompletedAlgClosure K) p).trans
      (absoluteGaloisGroupEquivAlgebraicClosure K♭ (Tilt (CompletedAlgClosure K) NormedField.valuation
          (normInteger (CompletedAlgClosure K)) normInteger_integers p)).symm)
variable (K p) in

def absoluteGaloisGroupTiltEquivOfCharP [CharP K p] :
    Field.absoluteGaloisGroup K ≃ₜ* Field.absoluteGaloisGroup K♭ :=
  absoluteGaloisGroupCongr K K♭ (tiltRingEquivOfCharP K p).symm
end Absolute
end GroundTheory.PAdicHodge


