-- Prove2me | solution 1 for Formalism.L2.Pj.pos_psiZ_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:51:47.730131+00:00
-- url     : https://prove2.me/submissions/c42bd2b5-a217-48e9-8767-afc54d82af82

import Definitions.hex_72.hex_eb.Def_Formalism_LocalToGlobal_ProjectiveLattices_PtOfSInst
import Definitions.hex_6a.hex_23.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLoc
import Definitions.hex_f9.hex_b0.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveInj
import Definitions.hex_f3.hex_dc.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveUnit
import Definitions.hex_d2.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_PtOfSPfBC
import Definitions.hex_1e.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_PtOfSPf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_82.hex_6e.Thm_Formalism_L2_Pj_CurveLoc_psiZ_apply
import Theorems.hex_7c.hex_68.Thm_Formalism_L2_Pj_CurveLoc_tmul_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TensorProduct
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
  (N : ℕ) {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL) {Ω : Type} [Field Ω] [Algebra B.KO Ω]
  (gF : X.Forms →ₐ[B.KO] Ω) {L : Type} [Field L] [Algebra (Kp X la N) L] (χ : RZs X la N Ω gF w →ₐ[Kp X la N] L)
namespace Formalism.L2.Pj
theorem _root_.solution (a : B.KO) :
    CurveLoc.psiZ X la N w gF (algebraMap B.KO Ω a) = algebraMap (Kp X la N) (RZs X la N Ω gF w)
      (algebraMap (X.Kl la) (Kp X la N) (algebraMap B.KO (X.Kl la) a)) := by
  rw [CurveLoc.psiZ_apply]
  have e1 : ((1 : X.Kl la) ⊗ₜ[B.KO] algebraMap B.KO Ω a : X.Kl la ⊗[B.KO] Ω) =
      algebraMap B.KO (X.Kl la) a ⊗ₜ[B.KO] (1 : Ω) := by
    rw [Algebra.algebraMap_eq_smul_one (A := Ω), Algebra.algebraMap_eq_smul_one (A := X.Kl la), ← TensorProduct.smul_tmul]
  rw [e1, CurveLoc.tmul_eq, one_mul, IsScalarTower.algebraMap_apply (Kp X la N) (RZ X la N Ω) (RZs X la N Ω gF w),
    Algebra.algebraMap_eq_smul_one (A := RZ X la N Ω)]
  rfl
end Formalism.L2.Pj
