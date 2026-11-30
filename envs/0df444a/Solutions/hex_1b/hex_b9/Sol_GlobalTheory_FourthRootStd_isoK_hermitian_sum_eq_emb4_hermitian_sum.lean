-- Prove2me | solution 1 for GlobalTheory.FourthRootStd.isoK_hermitian_sum_eq_emb4_hermitian_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:07:33.660588+00:00
-- url     : https://prove2.me/submissions/b443c197-deeb-491e-9f12-025519116c53

import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_19.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVSubRight
import Definitions.hex_12.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdChar
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_05.hex_c9.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkChi
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_7c.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyGaussianIntegralsCongrFact
import Definitions.hex_f3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanRangeEmb4EqTop
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1f.hex_48.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_emb_conj
import Theorems.hex_ea.hex_ca.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_emb_conj
import Theorems.hex_94.hex_68.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_sum_tau_trace
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open GlobalTheory GlobalTheory.FourthRootStd
open Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open Formalism.L2.Th1.F (cmTheta)
variable {D : D7}
namespace GlobalTheory.FourthRootStd
theorem _root_.solution (γ : IsoK D) (x y : Fin 4 → D.host.E) :
    ∑ w, D.host.φ₀ ((γ.g x w : D.host.K) : D.host.E) * conj (D.host.φ₀ ((γ.g y w : D.host.K) : D.host.E))
      = ∑ w, emb4 D x w * conj (emb4 D y w) := by
  calc ∑ w, D.host.φ₀ ((γ.g x w : D.host.K) : D.host.E) * conj (D.host.φ₀ ((γ.g y w : D.host.K) : D.host.E))
      = D.host.φ₀ (∑ w, algebraMap D.host.K D.host.E (γ.g x w)
          * D.host.conj (algebraMap D.host.K D.host.E (γ.g y w))) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun w _ => ?_
        rw [map_mul, CU.emb_conj]; rfl
    _ = D.host.φ₀ (algebraMap D.host.K D.host.E
          (∑ a, Algebra.trace D.host.K D.host.E (x a * D.host.conj (y a)))) := by rw [γ.isom]
    _ = ∑ a, D.host.φ₀ (algebraMap D.host.K D.host.E
          (Algebra.trace D.host.K D.host.E (x a * D.host.conj (y a)))) := by rw [map_sum, map_sum]
    _ = ∑ a, ∑ τ, TaylorLogMetric.embT D τ (x a * D.host.conj (y a)) :=
        Finset.sum_congr rfl fun a _ => by rw [FL.sum_tau_trace]; rfl
    _ = ∑ w, emb4 D x w * conj (emb4 D y w) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun τ _ => ?_
        rw [map_mul, CU.emb_conj]; rfl
end GlobalTheory.FourthRootStd
