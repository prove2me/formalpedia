-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.OneLetterPf.clsE_lc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:48:58.154514+00:00
-- url     : https://prove2.me/submissions/26ca5642-5566-4d9f-ae7e-1690c5419a3a

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_23.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEOneLetterDens
import Theorems.hex_83.hex_b8.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_opClos_lc
import Theorems.hex_3a.hex_38.Thm_Formalism_FourierDecayAlt_P5_HerC_RRi_lc
import Theorems.hex_b4.hex_d5.Thm_Formalism_FourierDecayAlt_P5_HerC_herKc_le_lc
import Theorems.hex_bc.hex_bc.Thm_Formalism_FourierDecayAlt_P5_HerC_jfCptLocAll


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
open Formalism.FourierDecayAlt.P.CutSE.OneLetterPf
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.CutSE.OneLetterPf
theorem _root_.solution (P : M.Par) (z z' : Fin (2 * P.r + P.k + 1) → ℂ) (π : Mx P.k P.r → (Wp →L[ℂ] Wp))
    (π' : Mx P.k P.r → (Wq →L[ℂ] Wq)) (X : ActualOps P.k P.r z z' π π') (μ : Measure (Mt P.k P.r))
    (L : R.LevelData (Pr (RadSp P.k P.r z z' π π')) P.r) (st : Fr.Start (Pr (RadSp P.k P.r z z' π π'))) (l0 : ℕ)
    (D : B.RealPlaceData P.k P.r Wp Wq) (hD : IsData P z z' π π' X μ L st l0) (hz : D.z = z) (hz' : D.z' = z')
    (hπ : D.π = π) (hπ' : D.π' = π') (l : Fin P.r) :
    ClsE S P z z' π π' X L st l0 D l ≤ lcSub P.k P.r z z' π π' := by
  have hle := herKc_le_lc (S := S) (st := st) (l0 := l0) (D := D) X hD.2.2.1
    (fun F Φ hF hΦ => jfCptLocAll Wp Wq P z z' π π' D F Φ hD.1 hz hz' hπ hπ' hF hΦ) 0
  refine opClos_lc X l _ (sup_le hle ?_)
  rw [Submodule.span_le]
  rintro _ ⟨w, hw, a, b, Ψ, hΨ, rfl⟩
  exact (RRi_lc X μ L st l0 hD 0 w hw.1.2.1 a b).1 _ (hle hΨ)
end Formalism.FourierDecayAlt.P.CutSE.OneLetterPf
