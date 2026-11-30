-- Prove2me | solution 1 for GlobalTheory.GLq.GalSer.map_eq_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:08:17.134508+00:00
-- url     : https://prove2.me/submissions/dbdc9291-6844-4555-bbbb-db14a807df4c

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_70.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexFieldAutActsHarishChandraCharactersStatement
import Definitions.hex_bd.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootsMinpolyPhi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.GalSer
open Formalism.CyclotomicNorms
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLq.GalSer
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] (s : R →* R) {x : R} (hx : IsOfFinOrder x) :
    ∃ a : ℕ, s x = x ^ a := by
  haveI : NeZero (orderOf x) := ⟨hx.orderOf_pos.ne'⟩
  have h1 : s x ^ orderOf x = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  obtain ⟨a, -, ha⟩ := (IsPrimitiveRoot.orderOf x).eq_pow_of_pow_eq_one h1
  exact ⟨a, ha.symm⟩
end GlobalTheory.GLq.GalSer
