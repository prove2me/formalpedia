-- Prove2me | solution 1 for GlobalTheory.HolDict.BorelK.exp_mem_kset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:45:51.560079+00:00
-- url     : https://prove2.me/submissions/dbf5507c-ac74-49e5-89fc-4a4d1de2bb2d

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_a1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexifiedDerivedActionIsLieActionStatement
import Definitions.hex_32.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalLowestKtypeKilledByCompactRoots
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.BorelK
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Mt n → (H →L[ℂ] H)}
namespace GlobalTheory.HolDict.BorelK
theorem _root_.solution {X : Mt n} (h1 : Xᴴ = -X) (h2 : Commute X (Formalism.REAL.Jm ε)) (t : ℝ) :
    NormedSpace.exp (t • X) ∈ Formalism.REAL.Kset ε := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
      Matrix.conjTranspose_smul, h1, star_trivial, smul_neg,
      ← Matrix.exp_add_of_commute (-(t • X)) (t • X) ((Commute.refl _).neg_left), neg_add_cancel]
    exact NormedSpace.exp_zero
  · let U : (Mt n)ˣ := ⟨Formalism.REAL.Jm ε, Formalism.REAL.Jm ε, Formalism.REAL.Jm_mul_self ε, Formalism.REAL.Jm_mul_self ε⟩
    have h3 : Formalism.REAL.Jm ε * (t • X) * Formalism.REAL.Jm ε = t • X := by
      rw [Matrix.mul_smul, Matrix.smul_mul, ← h2.eq, Matrix.mul_assoc, Formalism.REAL.Jm_mul_self, Matrix.mul_one]
    have h4 := Matrix.exp_units_conj U (t • X)
    change NormedSpace.exp (Formalism.REAL.Jm ε * (t • X) * Formalism.REAL.Jm ε) =
      Formalism.REAL.Jm ε * NormedSpace.exp (t • X) * Formalism.REAL.Jm ε at h4
    rw [h3] at h4
    calc NormedSpace.exp (t • X) * Formalism.REAL.Jm ε
        = Formalism.REAL.Jm ε * NormedSpace.exp (t • X) * Formalism.REAL.Jm ε * Formalism.REAL.Jm ε := by rw [← h4]
      _ = Formalism.REAL.Jm ε * NormedSpace.exp (t • X) := by
        rw [Matrix.mul_assoc, Formalism.REAL.Jm_mul_self, Matrix.mul_one]
end GlobalTheory.HolDict.BorelK
