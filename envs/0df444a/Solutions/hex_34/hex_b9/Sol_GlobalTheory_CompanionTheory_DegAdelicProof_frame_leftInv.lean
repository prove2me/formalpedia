-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DegAdelicProof.frame_leftInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:29:06.078222+00:00
-- url     : https://prove2.me/submissions/3bbb3abc-a929-4cfc-9d4a-9d110f354fc5

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_2b.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicDegreeFormula
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegAdelicProof
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n k : ℕ}
namespace GlobalTheory.CompanionTheory.DegAdelicProof
theorem _root_.solution (x : GA E n) (M : Matrix (Fin n) (Fin k) E) (L : Matrix (Fin k) (Fin n) E)
    (hLM : L * M = 1) :
    (L.map (algebraMap E (Ad E)) * x.val) * frame x M = 1 := by
  unfold frame
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc x.val, Units.mul_inv, Matrix.one_mul,
    ← Matrix.map_mul, hLM, Matrix.map_one _ (map_zero _) (map_one _)]
end GlobalTheory.CompanionTheory.DegAdelicProof
