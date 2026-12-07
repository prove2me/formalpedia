-- Prove2me | solution 1 for UpperTheory.GalN.absSpace_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:27:36.406573+00:00
-- url     : https://prove2.me/submissions/b718c2a1-e832-49d2-9b19-d1a47ff1f78d

import Definitions.hex_e0.hex_90.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_ScalarOfCharpoly
import Definitions.hex_e7.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_OfTempered
import Definitions.hex_61.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrreducibleWdEigenEqualNorm
import Definitions.hex_39.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedDirectSum
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RootsCharpolySmulMatrix
import Definitions.hex_39.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedRestriction
import Definitions.hex_ce.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_MonodromyFreeOfEigenvalueRatio

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial Module
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open UpperTheory UpperTheory.GalN
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace UpperTheory.GalN
theorem _root_.solution {f N : End ℂ V} {c : ℂ} (hN : ∀ v, f (N v) = c • N (f v)) {r : ℝ} {v : V} (hv : v ∈ absSpace f r) :
    N v ∈ absSpace f (‖c‖ * r) := by
  refine (iSup₂_le fun α hα u hu => ?_ : absSpace f r ≤ (absSpace f (‖c‖ * r)).comap N) hv
  refine Submodule.mem_iSup_of_mem (c * α) (Submodule.mem_iSup_of_mem (by rw [norm_mul, hα]) ?_)
  rw [End.mem_eigenspace_iff] at hu ⊢
  rw [hN, hu, map_smul, smul_smul]
end UpperTheory.GalN
