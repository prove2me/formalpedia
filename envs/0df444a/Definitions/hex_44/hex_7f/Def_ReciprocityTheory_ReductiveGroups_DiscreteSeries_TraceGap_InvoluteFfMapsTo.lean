-- Prove2me | Definitions.hex_44.hex_7f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_InvoluteFfMapsTo
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_InvoluteFfMapsTo
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T16:24:40.059941+00:00
-- url     : https://prove2.me/theorems/447fda61-304d-4ed7-9989-565926e32f03
-- title:
--   Involute Ff Maps To
-- statement:
--   Definitions and structural lemmas for Involute Ff Maps To, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/InvoluteFfMapsTo.lean

import Definitions.hex_de.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AlgebraMapInvFf
import Definitions.hex_17.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_MemHighestWeightSubIff
import Theorems.hex_01.hex_21.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_ff_physFock
import Theorems.hex_9f.hex_99.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_gc_support_phys
import Theorems.hex_51.hex_cf.Thm_ReciprocityTheory_ChartRestriction_DS_fock_inv_cm
import Theorems.hex_97.hex_61.Thm_ReciprocityTheory_ChartRestriction_DS_lf_cm_basis_of_not_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
theorem involute_physFock {x : Fock n} (hx : x ∈ physFock ε) : CliffordAlgebra.involute x ∈ physFock ε := by
  simp only [physFock, Submodule.mem_iInf, LinearMap.mem_ker] at hx ⊢
  intro i a hia
  have h := LinearMap.congr_fun (fock_inv_cm i a) x
  simp only [Module.End.mul_apply, AlgHom.toLinearMap_apply, LinearMap.neg_apply, hx i a hia, map_zero] at h
  exact neg_eq_zero.mp h.symm
theorem involute_ff_mapsTo (k : Matrix (Fin n) (Fin n) ℂ) :
    ∀ x ∈ physFock ε, (CliffordAlgebra.involute.toLinearMap ∘ₗ (ff ε k).toLinearMap) x ∈ physFock ε := by
  intro x hx
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  exact involute_physFock (ff_physFock k hx)
theorem physWedge_mem (S : LfIdx ε) : fockBasis n S.1 ∈ physFock ε := by
  simp only [physFock, Submodule.mem_iInf, LinearMap.mem_ker]
  intro i a hia
  have hm : finProdFinEquiv (i, a) ∉ S.1 := by
    intro h
    have := S.2 h
    rw [lfPhysModes, Finset.mem_filter, Equiv.symm_apply_apply] at this
    exact hia this.2
  exact lf_cm_basis_of_not_mem (x := (i, a)) hm
theorem physWedge_li :
    LinearIndependent ℂ (fun S : LfIdx ε => (⟨fockBasis n S.1, physWedge_mem S⟩ : physFock ε)) := by
  apply LinearIndependent.of_comp (physFock ε).subtype
  exact (fockBasis n).linearIndependent.comp _ Subtype.val_injective
theorem phys_eq_sum (y : physFock ε) :
    (y : Fock n) = ∑ S : LfIdx ε, (fockBasis n).repr y S.1 • fockBasis n S.1 := by
  calc (y : Fock n) = ∑ T, (fockBasis n).repr y T • fockBasis n T := ((fockBasis n).sum_repr _).symm
    _ = ∑ T ∈ univ.filter (fun T => T ⊆ lfPhysModes ε), (fockBasis n).repr y T • fockBasis n T := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun T _ => ?_
        split_ifs with h
        · rfl
        · have h0 : (fockBasis n).repr y T = 0 := by
            by_contra h0
            exact h (gc_support_phys y.2 (by rwa [Module.Basis.coord_apply]))
          rw [h0, zero_smul]
    _ = ∑ S : LfIdx ε, (fockBasis n).repr y S.1 • fockBasis n S.1 :=
        Finset.sum_subtype _ (fun T => by simp) _
theorem physWedge_span :
    ⊤ ≤ Submodule.span ℂ (Set.range (fun S : LfIdx ε => (⟨fockBasis n S.1, physWedge_mem S⟩ : physFock ε))) := by
  intro y _
  have hy : y = ∑ S : LfIdx ε, (fockBasis n).repr y S.1 • (⟨fockBasis n S.1, physWedge_mem S⟩ : physFock ε) := by
    apply Subtype.ext
    conv_lhs => rw [phys_eq_sum y]
    rw [Submodule.coe_sum]
    rfl
  rw [hy]
  exact Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, rfl⟩)
def physBasis (ε : Fin n → Bool) : Module.Basis (LfIdx ε) ℂ (physFock ε) :=
  Module.Basis.mk physWedge_li physWedge_span
end ReciprocityTheory.ChartRestriction.DS.TRGap


