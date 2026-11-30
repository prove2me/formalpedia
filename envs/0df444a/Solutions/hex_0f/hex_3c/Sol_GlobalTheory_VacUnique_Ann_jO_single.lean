-- Prove2me | solution 1 for GlobalTheory.VacUnique.Ann.jO_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:57:52.221779+00:00
-- url     : https://prove2.me/submissions/3aff1406-c23f-4167-bcd1-048fb1daf89a

import Mathlib
import Definitions.hex_08.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmAtSmulRight
import Definitions.hex_b3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharacterHalfSymplecticFormRealPointStatement
import Definitions.hex_dd.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothIffRealCoordinatesAndRealLines
import Definitions.hex_b9.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FockVacuumAnnihilationEquationRealCoordinates
import Theorems.hex_fb.hex_a2.Thm_GlobalTheory_VacUnique_jO_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.VacUnique
open GlobalTheory GlobalTheory.VacUnique GlobalTheory.VacUnique.Ann
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D}
open Classical
namespace GlobalTheory.VacUnique.Ann
theorem _root_.solution (S T : HSp D) (sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ)
    (sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ) (τ : D.what₂.Tau)
    (z : Matrix (Fin T.rank) (Fin S.rank) ℂ) :
    jO S T sS sT (Pi.single τ z) = Pi.single τ (cplxO (sS τ) (sT τ) z) := by
  funext τ'
  rw [jO_apply]
  by_cases e : τ' = τ
  · subst e
    have e1 : ∀ y : Matrix (Fin T.rank) (Fin S.rank) ℂ, (Pi.single τ' y : RW T S) τ' = y :=
      fun _ => Pi.single_eq_same _ _
    rw [e1, e1]
  · have e1 : ∀ y : Matrix (Fin T.rank) (Fin S.rank) ℂ, (Pi.single τ y : RW T S) τ' = 0 :=
      fun _ => Pi.single_eq_of_ne e _
    rw [e1, e1]
    show Complex.I • (sT τ' * (0 : Matrix (Fin T.rank) (Fin S.rank) ℂ) * sS τ') = (0 : Matrix (Fin T.rank) (Fin S.rank) ℂ)
    rw [Matrix.mul_zero, Matrix.zero_mul, smul_zero]
end GlobalTheory.VacUnique.Ann
