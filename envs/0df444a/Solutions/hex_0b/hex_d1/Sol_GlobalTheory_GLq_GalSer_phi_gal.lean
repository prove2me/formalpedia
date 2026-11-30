-- Prove2me | solution 1 for GlobalTheory.GLq.GalSer.phi_gal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:14:01.045669+00:00
-- url     : https://prove2.me/submissions/7863b281-4a6a-42a5-92ff-9aed1c62770b

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_70.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexFieldAutActsHarishChandraCharactersStatement
import Definitions.hex_bd.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootsMinpolyPhi
import Theorems.hex_5e.hex_57.Thm_GlobalTheory_GLq_GalSer_finOrder
import Theorems.hex_36.hex_dd.Thm_GlobalTheory_GLq_GalSer_map_eq_pow
import Theorems.hex_ff.hex_49.Thm_GlobalTheory_GLq_GalSer_phi_pow
import Theorems.hex_f7.hex_f4.Thm_GlobalTheory_GLq_GalSer_phi_zero
import Theorems.hex_88.hex_e2.Thm_P2M_GlobalTheory_GLq_GalSer_phi_pow__6e2f8625d4df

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
theorem _root_.solution (L : LabelDatum g) (τ : ℂ ≃+* ℂ) (s : Fbar g ≃ₐ[ZMod g] Fbar g) (x : Fbar g) :
    phi L τ (s x) = s (phi L τ x) := by
  by_cases hx : x = 0
  · rw [hx, map_zero, phi_zero, map_zero]
  · obtain ⟨b, hb⟩ := map_eq_pow (s : Fbar g →* Fbar g) (finOrder hx)
    have hb' : s x = x ^ b := hb
    obtain ⟨a, ha, -⟩ := phi_pow L τ x
    rw [hb', phi_pow', ha, map_pow, hb', ← pow_mul, ← pow_mul, mul_comm]
end GlobalTheory.GLq.GalSer
