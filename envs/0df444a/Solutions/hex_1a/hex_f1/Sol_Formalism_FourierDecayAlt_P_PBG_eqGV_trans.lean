-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.eqGV_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:16:27.479097+00:00
-- url     : https://prove2.me/submissions/99fb72ee-e36c-4812-b1af-be1288da91bc

import Definitions.hex_e6.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWave
import Definitions.hex_ba.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LagrangeExtraction
import Definitions.hex_f2.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGDegW
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] {S : Type}
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution {x y z : Wd.Ix S → B.Mat k ρ → (Wq →L[ℂ] Wp)} (h₁ : EqGV x y) (h₂ : EqGV y z) : EqGV x z :=
  fun a g hg => (h₁ a g hg).trans (h₂ a g hg)
end Formalism.FourierDecayAlt.P.PBG
