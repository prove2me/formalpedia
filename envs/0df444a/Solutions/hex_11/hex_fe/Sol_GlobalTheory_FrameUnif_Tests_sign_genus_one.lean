-- Prove2me | solution 1 for GlobalTheory.FrameUnif.Tests.sign_genus_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:44:14.389518+00:00
-- url     : https://prove2.me/submissions/f500a9f8-7f6e-40d0-98bb-c11be7310c31

import Mathlib
import Definitions.hex_eb.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_NormConst
import Definitions.hex_e5.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PowFourComplementaryModEight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameUnif GlobalTheory.FrameUnif.Tests
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
namespace GlobalTheory.FrameUnif.Tests
theorem _root_.solution (t : ℂ) (ht : 0 < t.im) :
    (hermForm (g := 1) (fun _ _ => ((t.im⁻¹ : ℝ) : ℂ)) (fun _ => 1) (fun _ => t)).im =
      -(omegaStd (h := 1) (Pi.single (Sum.inl 0) 1) (Pi.single (Sum.inr 0) 1) : ℤ) := by
  simp [hermForm, omegaStd, Matrix.mulVec, dotProduct, ← Complex.ofReal_inv, ht.ne']
end GlobalTheory.FrameUnif.Tests
