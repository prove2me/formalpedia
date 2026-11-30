-- Prove2me | Definitions.hex_44.hex_f6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinB
-- name    : Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinB
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T05:46:34.12316+00:00
-- url     : https://prove2.me/theorems/44f672fd-d26b-4bc2-bda1-450690d5b5ca
-- title:
--   Phi CMin B
-- statement:
--   Definitions and structural lemmas for Phi CMin B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/PhiCMinB.lean

import Definitions.hex_b6.hex_3b.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinA
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_80.hex_43.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_tr_ed_int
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
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin
open NumberField Module Formalism.MainNotions.ModuliIntegralCharts ComplexConjugate
variable {E : Type} [Field E] [NumberField E] {Y : Type} [AddCommGroup Y] [Module (𝓞 E) Y]
def comp (η : Y →ₗ[ℤ] ℝ) (σ : E →+* ℂ) (a : Y) : ℂ :=
  ∑ i, (η (RingOfIntegers.basis E i • a) : ℂ) * σ (ed E i)
theorem comp_add (η : Y →ₗ[ℤ] ℝ) (σ : E →+* ℂ) (a b : Y) :
    comp η σ (a + b) = comp η σ a + comp η σ b := by
  simp only [comp, smul_add, map_add, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
theorem comp_fadd (η ζ : Y →ₗ[ℤ] ℝ) (σ : E →+* ℂ) (a : Y) :
    comp (η + ζ) σ a = comp η σ a + comp ζ σ a := by
  simp only [comp, LinearMap.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
theorem comp_fsmul (r : ℝ) (η : Y →ₗ[ℤ] ℝ) (σ : E →+* ℂ) (a : Y) :
    comp (r • η) σ a = r * comp η σ a := by
  simp only [comp, LinearMap.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
def compL (σ : E →+* ℂ) (a : Y) : (Y →ₗ[ℤ] ℝ) →ₗ[ℝ] ℂ where
  toFun η := comp η σ a
  map_add' η ζ := comp_fadd η ζ σ a
  map_smul' r η := by rw [comp_fsmul, RingHom.id_apply, Complex.real_smul]
theorem key_exp (u : 𝓞 E) (j : Free.ChooseBasisIndex ℤ (𝓞 E)) :
    ∑ i, (((RingOfIntegers.basis E).repr (RingOfIntegers.basis E i * u) j : ℤ) : E) * ed E i =
      ed E j * (u : E) := by
  conv_rhs => rw [← (ed E).sum_repr (ed E j * (u : E))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hr : (ed E).repr (ed E j * (u : E)) i
      = ((RingOfIntegers.basis E).repr (RingOfIntegers.basis E i * u) j : ℚ) := by
    rw [ed, LinearMap.BilinForm.dualBasis_repr_apply, ← ed, Algebra.traceForm_apply,
      ← tr_ed_int, integralBasis_apply]
    congr 1
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul]
    ring
  rw [hr, Algebra.smul_def]
  simp
theorem smul_expand (u : 𝓞 E) (i : Free.ChooseBasisIndex ℤ (𝓞 E)) (a : Y) :
    RingOfIntegers.basis E i • u • a = ∑ j, (RingOfIntegers.basis E).repr
      (RingOfIntegers.basis E i * u) j • (RingOfIntegers.basis E j • a) := by
  rw [← mul_smul]
  conv_lhs => rw [← (RingOfIntegers.basis E).sum_repr (RingOfIntegers.basis E i * u)]
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => smul_assoc _ _ _
theorem comp_smul (η : Y →ₗ[ℤ] ℝ) (σ : E →+* ℂ) (u : 𝓞 E) (a : Y) :
    comp η σ (u • a) = σ (u : E) * comp η σ a := by
  have hk : ∀ j, ∑ i, (((RingOfIntegers.basis E).repr (RingOfIntegers.basis E i * u) j : ℤ) : ℂ)
      * σ (ed E i) = σ (ed E j) * σ (u : E) := fun j => by
    have := congrArg σ (key_exp u j)
    simpa [map_sum, map_mul, map_intCast] using this
  unfold comp
  simp_rw [smul_expand u _ a, map_sum, map_zsmul, zsmul_eq_mul]
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, mul_comm (σ (u : E)), ← hk j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
def smulZ (u : 𝓞 E) : Y →ₗ[ℤ] Y where
  toFun y := u • y
  map_add' := smul_add u
  map_smul' n y := smul_comm u n y
variable (E) in

def Pf (η ζ : Y →ₗ[ℤ] ℝ) (a c : Y) : ℝ :=
  (∑ σ : E →+* ℂ, (comp η σ a * conj (comp ζ σ c) + comp ζ σ a * conj (comp η σ c))).re
theorem Pf_add_left (η ζ : Y →ₗ[ℤ] ℝ) (a b c : Y) :
    Pf E η ζ (a + b) c = Pf E η ζ a c + Pf E η ζ b c := by
  simp only [Pf, comp_add, Complex.re_sum, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun σ _ => by ring
theorem Pf_add_right (η ζ : Y →ₗ[ℤ] ℝ) (a b c : Y) :
    Pf E η ζ a (b + c) = Pf E η ζ a b + Pf E η ζ a c := by
  simp only [Pf, comp_add, map_add, Complex.re_sum, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun σ _ => by ring
theorem Pf_symm (η ζ : Y →ₗ[ℤ] ℝ) (a c : Y) : Pf E η ζ a c = Pf E η ζ c a := by
  simp only [Pf, Complex.re_sum, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  exact Finset.sum_congr rfl fun σ _ => by ring
theorem Pf_comm (η ζ : Y →ₗ[ℤ] ℝ) (a c : Y) : Pf E η ζ a c = Pf E ζ η a c := by
  simp only [Pf, Complex.re_sum, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  exact Finset.sum_congr rfl fun σ _ => by ring
theorem Pf_fadd (η η' ζ : Y →ₗ[ℤ] ℝ) (a c : Y) :
    Pf E (η + η') ζ a c = Pf E η ζ a c + Pf E η' ζ a c := by
  simp only [Pf, comp_fadd, map_add, Complex.re_sum, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun σ _ => by ring
theorem Pf_fsmul (r : ℝ) (η ζ : Y →ₗ[ℤ] ℝ) (a c : Y) :
    Pf E (r • η) ζ a c = r * Pf E η ζ a c := by
  simp only [Pf, comp_fsmul, map_mul, Complex.conj_ofReal, Complex.re_sum, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by ring
section Forms
variable {cj : E → E} (hcj : ∀ (φ : E →+* ℂ) (z : E), φ (cj z) = star (φ z))
include hcj
theorem Pf_bal (η ζ : Y →ₗ[ℤ] ℝ) (c c' : 𝓞 E) (h : (c' : E) = cj (c : E)) (a b : Y) :
    Pf E η ζ (c • a) b = Pf E η ζ a (c' • b) := by
  have hs : ∀ σ : E →+* ℂ, conj (σ (c' : E)) = σ (c : E) := fun σ => by
    rw [h, hcj]; simp
  simp only [Pf, comp_smul, map_mul, hs]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => by ring
omit hcj in
variable (E) in

def PfB (η ζ : Y →ₗ[ℤ] ℝ) : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ :=
  (AddMonoidHom.mk' (fun a => (AddMonoidHom.mk' (fun c => Pf E η ζ a c)
      (Pf_add_right η ζ a)).toIntLinearMap)
    (fun a b => LinearMap.ext fun c => Pf_add_left η ζ a b c)).toIntLinearMap
theorem PfB_mem (η ζ : Y →ₗ[ℤ] ℝ) : PfB E η ζ ∈ SymB cj Y :=
  ⟨fun a b => Pf_symm η ζ a b, fun c c' h a b => Pf_bal hcj η ζ c c' h a b⟩
def Pm : (Y →ₗ[ℤ] ℝ) →ₗ[ℝ] (Y →ₗ[ℤ] ℝ) →ₗ[ℝ] SymB cj Y :=
  LinearMap.mk₂ ℝ (fun η ζ => ⟨PfB E η ζ, PfB_mem hcj η ζ⟩)
    (fun η η' ζ => Subtype.ext (LinearMap.ext₂ fun a c => Pf_fadd η η' ζ a c))
    (fun r η ζ => Subtype.ext (LinearMap.ext₂ fun a c => Pf_fsmul r η ζ a c))
    (fun η ζ ζ' => Subtype.ext (LinearMap.ext₂ fun a c => by
      show Pf E η (ζ + ζ') a c = Pf E η ζ a c + Pf E η ζ' a c
      rw [Pf_comm, Pf_fadd, Pf_comm η ζ, Pf_comm η ζ']))
    (fun r η ζ => Subtype.ext (LinearMap.ext₂ fun a c => by
      show Pf E η (r • ζ) a c = r * Pf E η ζ a c
      rw [Pf_comm, Pf_fsmul, Pf_comm η ζ]))
end Forms
end Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin


