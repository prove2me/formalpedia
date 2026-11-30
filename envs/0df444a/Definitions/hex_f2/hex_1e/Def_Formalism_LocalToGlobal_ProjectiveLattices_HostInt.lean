-- Prove2me | Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_HostInt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T04:17:17.29122+00:00
-- url     : https://prove2.me/theorems/f21e7738-3252-4db8-ae48-d11c4e2aae58
-- title:
--   Host Int
-- statement:
--   Definitions and structural lemmas for Host Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/HostInt.lean

import Mathlib
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj
open NumberField Formalism.BasicNotions FractionalIdeal
open scoped Pointwise
section HostInt
local instance instStarHermitianHost (D : D7) : StarRing D.host.E := D.host.cmStar
abbrev NAA (D : D7) : Submodule (𝓞 D.host.E) D.host.E :=
  ((D.host.AA * D.host.AAbar : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) :
    Submodule (𝓞 D.host.E) D.host.E)
end HostInt
section Unimod
local instance instStarUnitaryHost (D : D7) : StarRing D.host.E := D.host.cmStar
theorem trace_sep (D : D7) {w : D.host.E}
    (h : ∀ c : 𝓞 D.host.E, Algebra.trace ℚ D.host.E (w * algebraMap (𝓞 D.host.E) D.host.E c) = 0) : w = 0 := by
  apply (traceForm_nondegenerate ℚ D.host.E).1 w
  intro e
  obtain ⟨n, hn, hint⟩ := exists_integral_multiples ℤ ℚ ({e} : Finset D.host.E)
  have h1 := h ⟨n • e, hint e (Finset.mem_singleton_self e)⟩
  have h2 : Algebra.trace ℚ D.host.E (w * (n • e)) = 0 := h1
  rw [mul_smul_comm, map_zsmul, smul_eq_zero] at h2
  rw [Algebra.traceForm_apply]
  exact h2.resolve_left hn
theorem trace_rep (D : D7) (g : 𝓞 D.host.E →ₗ[ℤ] ℤ) : ∃ z : D.host.E, ∀ c : 𝓞 D.host.E,
    Algebra.trace ℚ D.host.E (z * algebraMap (𝓞 D.host.E) D.host.E c) = g c := by
  have hB := traceForm_nondegenerate ℚ D.host.E
  let db := (Algebra.traceForm ℚ D.host.E).dualBasis hB (integralBasis D.host.E)
  refine ⟨∑ i, ((g (RingOfIntegers.basis D.host.E i) : ℤ) : ℚ) • db i, ?_⟩
  have key : ∀ i k, Algebra.trace ℚ D.host.E (db i * integralBasis D.host.E k) = if k = i then 1 else 0 := by
    intro i k
    rw [← Algebra.traceForm_apply]
    exact (Algebra.traceForm ℚ D.host.E).apply_dualBasis_left hB _ i k
  have hj : ∀ k, Algebra.trace ℚ D.host.E ((∑ i, ((g (RingOfIntegers.basis D.host.E i) : ℤ) : ℚ) • db i) *
      algebraMap (𝓞 D.host.E) D.host.E (RingOfIntegers.basis D.host.E k)) = g (RingOfIntegers.basis D.host.E k) := by
    intro k
    rw [← integralBasis_apply, Finset.sum_mul, map_sum]
    simp_rw [smul_mul_assoc, map_smul, key]
    simp
  intro c
  conv_lhs => rw [← (RingOfIntegers.basis D.host.E).sum_repr c]
  conv_rhs => rw [← (RingOfIntegers.basis D.host.E).sum_repr c]
  simp only [map_sum, map_zsmul, Finset.mul_sum, mul_smul_comm, hj, Int.cast_sum, smul_eq_mul, Int.cast_mul]
  simp only [zsmul_eq_mul]
end Unimod
section Main
local instance instStarModuleHost (D : D7) : StarRing D.host.E := D.host.cmStar
def zOf (D : D7) (j : ℕ) (f : latW D j →ₗ[ℤ] ℤ) (y : latW D j) : D.host.E :=
  (trace_rep D (f.comp ((LinearMap.toSpanSingleton (𝓞 D.host.E) (latW D j) y).restrictScalars ℤ))).choose
theorem zOf_spec (D : D7) (j : ℕ) (f : latW D j →ₗ[ℤ] ℤ) (y : latW D j) (c : 𝓞 D.host.E) :
    Algebra.trace ℚ D.host.E (zOf D j f y * algebraMap (𝓞 D.host.E) D.host.E c) = f (c • y) :=
  (trace_rep D _).choose_spec c
def phiOf (D : D7) (j : ℕ) (f : latW D j →ₗ[ℤ] ℤ) : latW D j →ₗ[𝓞 D.host.E] D.host.E where
  toFun := zOf D j f
  map_add' y y' := by
    have := trace_sep D (w := zOf D j f (y + y') - (zOf D j f y + zOf D j f y')) (fun c => by
      rw [sub_mul, add_mul, map_sub, map_add, zOf_spec, zOf_spec, zOf_spec, smul_add, map_add]
      push_cast; ring)
    exact sub_eq_zero.1 this
  map_smul' c' y := by
    have := trace_sep D (w := zOf D j f (c' • y) - algebraMap (𝓞 D.host.E) D.host.E c' * zOf D j f y) (fun c => by
      rw [sub_mul, map_sub, zOf_spec,
        show algebraMap (𝓞 D.host.E) D.host.E c' * zOf D j f y * algebraMap (𝓞 D.host.E) D.host.E c =
          zOf D j f y * algebraMap (𝓞 D.host.E) D.host.E (c * c') by rw [map_mul]; ring,
        zOf_spec, mul_smul, sub_self])
    rw [RingHom.id_apply, Algebra.smul_def]
    exact sub_eq_zero.1 this
end Main
end Formalism.L2.Pj


