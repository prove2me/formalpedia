-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Wt.prod_rename_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:14:47.970354+00:00
-- url     : https://prove2.me/submissions/54bbfb13-0d3d-4822-abe3-2b619a2798e0

import Definitions.hex_9d.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_ThFacts
import Definitions.hex_bb.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_WeightDeterminantTwists_CoeffScale
import Definitions.hex_f2.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_WeightDeterminantTwists_FinMH
import Definitions.hex_02.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_MemHomogeneousExponentsOneBlock
import Theorems.hex_32.hex_62.Thm_UpperTheory_V_Z_Sym_Wt_glue_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open MvPolynomial
namespace UpperTheory.V.Z.Sym.Wt
variable {K : Type} [Fintype K] {d : ℕ}
private theorem glue_eq_sum_mapDomain_inB (ν : K → (Unit × Fin d →₀ ℕ)) :
    glue ν = ∑ k, (ν k).mapDomain (inB k) := by
  ext ⟨k, i⟩
  rw [glue_apply, Finsupp.finset_sum_apply, Finset.sum_eq_single k]
  · have hinj : Function.Injective (inB (d := d) k) := by
      rintro ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩ h
      simp only [inB, Prod.mk.injEq] at h
      rw [h.2]
    exact (Finsupp.mapDomain_apply hinj (ν k) ((), i)).symm
  · intro k' _ hk
    apply Finsupp.mapDomain_notin_range
    rintro ⟨p, hp⟩
    simp only [inB, Prod.mk.injEq] at hp
    exact hk hp.1
  · intro h
    exact absurd (Finset.mem_univ k) h
end UpperTheory.V.Z.Sym.Wt
end
end

set_option autoImplicit false
noncomputable section
open MvPolynomial
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Wt
variable {K : Type} [Fintype K] {d : ℕ}
namespace UpperTheory.V.Z.Sym.Wt
theorem _root_.solution (ν : K → (Unit × Fin d →₀ ℕ)) (c : K → ℂ) :
    ∏ k, rename (inB k) (monomial (ν k) (c k)) = monomial (glue ν) (∏ k, c k) := by
  simp_rw [rename_monomial]
  rw [← monomial_sum_prod, glue_eq_sum_mapDomain_inB]
end UpperTheory.V.Z.Sym.Wt
