-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CV.LocalPlacePositivity.gram_re_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:48:23.467119+00:00
-- url     : https://prove2.me/submissions/2c4b3d3b-fc66-4cdd-9e79-fa0d7a9f12da

import Definitions.hex_d4.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_OneVanish
import Definitions.hex_e3.hex_56.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_CVEmbInfSelf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CV PositivityTheory.Rg.BcB.CV.LocalPlacePositivity
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace PositivityTheory.Rg.BcB.CV.LocalPlacePositivity
theorem _root_.solution {r : ℕ} (B : Matrix (Fin n) (Fin r) ℂ) (L : Matrix (Fin r) (Fin n) ℂ) (hL : L * B = 1) :
    0 < (Bᴴ * B).det.re := by
  have hps : (Bᴴ * B).PosSemidef := posSemidef_conjTranspose_mul_self B
  have h0 : (Bᴴ * B).det ≠ 0 := by
    intro h
    obtain ⟨w, hw, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    apply hw
    have h1 : B *ᵥ w = 0 := (conjTranspose_mul_self_mulVec_eq_zero B w).1 hw0
    calc w = (L * B) *ᵥ w := by rw [hL, Matrix.one_mulVec]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
  have hpos : 0 < (Bᴴ * B).det := lt_of_le_of_ne hps.det_nonneg (Ne.symm h0)
  exact (Complex.pos_iff.1 hpos).1
end PositivityTheory.Rg.BcB.CV.LocalPlacePositivity
