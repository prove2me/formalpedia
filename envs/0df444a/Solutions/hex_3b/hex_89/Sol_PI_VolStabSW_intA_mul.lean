-- Prove2me | solution 1 for PI.VolStabSW.intA_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:07:56.772729+00:00
-- url     : https://prove2.me/submissions/5b937474-9f0e-48ad-bd90-cb33415490ca

import Mathlib
import Definitions.hex_2b.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensHL
import Definitions.hex_c7.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DensVDx
import Definitions.hex_e2.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensHH
import Theorems.hex_70.hex_b9.Thm_PI_VolStabSW_intA_sum
import Theorems.hex_f7.hex_ad.Thm_PI_VolStabSW_intA_smul
import Theorems.hex_f3.hex_22.Thm_PI_VolStabSW_intA_incl
import Theorems.hex_5b.hex_2f.Thm_PI_VolStabSW_incl_eq_tmul
import Theorems.hex_1d.hex_d3.Thm_PI_VolStabSW_PositiveNearLattice_eq_sum_crd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.VolFromSW
  Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {d : ℕ}
  (b : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F))
variable {b v}
namespace PI.VolStabSW
theorem _root_.solution (hg : ∀ k l m, algebraMap F (Fv F v) (b.repr (b k * b l) m) ∈
      v.adicCompletionIntegers F)
    {z w : Fv F v ⊗[F] E} (hz : intA b v z) (hw : intA b v w) : intA b v (z * w) := by
  rw [PositiveNearLattice.eq_sum_crd b (Fv F v) z, PositiveNearLattice.eq_sum_crd b (Fv F v) w, Finset.sum_mul_sum]
  refine intA_sum _ _ fun i _ => intA_sum _ _ fun j _ => ?_
  rw [smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← incl_eq_tmul]
  exact intA_smul (mul_mem (hz i) (hw j)) (intA_incl _ (hg i j))
end PI.VolStabSW
