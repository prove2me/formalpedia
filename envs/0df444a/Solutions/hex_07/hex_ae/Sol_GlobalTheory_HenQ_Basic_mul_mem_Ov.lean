-- Prove2me | solution 1 for GlobalTheory.HenQ.Basic.mul_mem_Ov
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:42:24.033955+00:00
-- url     : https://prove2.me/submissions/d877d0af-0c59-4ad3-b1fb-08934cbc1f4f

import Mathlib
import Definitions.hex_39.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocPoly
import Definitions.hex_8d.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_ExistsCombComb
import Definitions.hex_af.hex_10.Def_GroundTheory_AutomorphicForms_MacdonaldWhittakerHecke
import Definitions.hex_ab.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClopenKGLInvEntries
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GroundTheory.Automorphic UpperTheory.V.Af
open GlobalTheory.CuspRep (GA Af Ad pFin pLoc)
open GlobalTheory GlobalTheory.HenQ GlobalTheory.HenQ.Basic
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace GlobalTheory.HenQ.Basic
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) (M N : Matrix (Fin n) (Fin n) (w.adicCompletion K))
    (hM : ∀ i j, M i j ∈ Formalism.UG.Ov K w) (hN : ∀ i j, N i j ∈ Formalism.UG.Ov K w) :
    ∀ i j, (M * N) i j ∈ Formalism.UG.Ov K w := fun i j => by
  rw [Matrix.mul_apply]
  exact Subring.sum_mem _ fun k _ => Subring.mul_mem _ (hM i k) (hN k j)
end GlobalTheory.HenQ.Basic
