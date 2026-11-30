-- Prove2me | Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:05:47.620857+00:00
-- url     : https://prove2.me/theorems/d843bca0-b10d-5674-9b8e-a0f487547975
-- title:
--   Is Zero Chains
-- statement:
--   Definitions and structural lemmas for Is Zero Chains, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsZeroChains.lean

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
namespace GlobalTheory.EtC.CupSpec
variable {R : Type} [CommRing R]
def mapHom (F G : Shv R) {U : Scheme.{0}} (x : Sec F U) : (F ⟶ G) →+ Sec G U :=
  AddMonoidHom.mk' (fun φ => Sec.map φ x) (fun _ _ => rfl)
variable {E : Spc} {I : Cx R} {n : ℤ}
theorem ev_add (a b : Cochain ((chains R).obj E) I n) (p : ℕ) (s : ℤ) (h : -(p : ℤ) + n = s) (U : Scheme.{0}) (x : Sx E p U) :
    ev (a + b) p s h U x = ev a p s h U x + ev b p s h U x := by
  simp [ev, Cochain.add_v]
def evHom (I : Cx R) (n : ℤ) (p : ℕ) (s : ℤ) (h : -(p : ℤ) + n = s) (U : Scheme.{0}) (x : Sx E p U) :
    Cochain ((chains R).obj E) I n →+ Sec (I.X s) U :=
  AddMonoidHom.mk' (fun a => ev a p s h U x) (fun a b => ev_add a b p s h U x)
end GlobalTheory.EtC.CupSpec
end


