-- Prove2me | Definitions.hex_b5.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_SumT0MulRatioEqOne
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_SumT0MulRatioEqOne
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:02:25.092907+00:00
-- url     : https://prove2.me/theorems/b59bbdac-aa94-5568-ad56-e2f75ae2a08d
-- title:
--   Sum T0 Mul Ratio Eq One
-- statement:
--   Definitions and structural lemmas for Sum T0 Mul Ratio Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/SumT0MulRatioEqOne.lean

import Definitions.hex_66.hex_f4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PowMapMemOfPowMulMem
import Definitions.hex_76.hex_1d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RestrictionEqZeroIffMemVanishingFiltration
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_38.hex_ee.Thm_Formalism_L2_Pj_GenericSectionMinimum_IsDer_der_one
import Theorems.hex_fa.hex_57.Thm_Formalism_L2_Pj_GenericSectionMinimum_IsDer_der_pow_succ
import Theorems.hex_4c.hex_a3.Thm_Formalism_L2_Pj_GenericSectionMinimum_IsDer_der_sum
import Theorems.hex_ef.hex_c5.Thm_Formalism_L2_Pj_GenericSectionMinimum_IsDer_der_zero
import Theorems.hex_e2.hex_7c.Thm_Formalism_L2_Pj_GenericSectionMinimum_IsDer_ofLoc
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
namespace Formalism.L2.Pj.GenericSectionMinimum
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain TensorProduct
theorem isDer_tensor {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing M] [Algebra R M]
    (d : A →ₗ[R] A) (hd : IsDer d) : IsDer (TensorProduct.map d (LinearMap.id : M →ₗ[R] M)) := by
  refine ⟨fun x y => map_add _ x y, fun x y => ?_⟩
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b n =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
      rw [hd.mul, TensorProduct.add_tmul, mul_comm n m]
    | add y z hy hz =>
      rw [mul_add, map_add, hy, hz, map_add, mul_add]
      ring
  | add x z hx hz =>
    rw [add_mul, map_add, hx, hz, map_add, add_mul]
    ring
theorem der_div_eq_zero {L : Type*} [Field L] {δ : L → L} (h : IsDer δ) {x y : L} (hx : δ x = 0) (hy : δ y = 0) :
    δ (x / y) = 0 := by
  by_cases hy0 : y = 0
  · rw [hy0, div_zero, h.der_zero]
  · have e := h.mul (x / y) y
    rw [div_mul_cancel₀ x hy0, hx, hy, mul_zero, zero_add] at e
    exact (mul_eq_zero.mp e.symm).resolve_left hy0
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j)
  (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ)
theorem exists_derKp (p : Idx D j N) : ∃ δ : Kp X la N → Kp X la N, IsDer δ ∧
    (∀ f : Pol X la N, δ (algebraMap (Op X la N) (Kp X la N) (algebraMap (Pol X la N) (Op X la N) f)) =
      algebraMap (Op X la N) (Kp X la N) (algebraMap (Pol X la N) (Op X la N) (MvPolynomial.pderiv p f))) ∧
    ∀ c : X.Kl la, δ (algebraMap (X.Kl la) (Kp X la N) c) = 0 := by
  obtain ⟨δ, hδ, hf⟩ := IsDer.ofLoc (gI X la N).primeCompl
    (fun f => algebraMap (Pol X la N) (Op X la N) (MvPolynomial.pderiv p f))
    (fun x y => by simp only [map_add])
    (fun x y => by simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul])
  obtain ⟨δ', hδ', h'⟩ := IsDer.ofLoc (nonZeroDivisors (Op X la N))
    (fun z => algebraMap (Op X la N) (Kp X la N) (δ z))
    (fun x y => by simp only [hδ.add, map_add]) (fun x y => by simp only [hδ.mul, map_add, map_mul])
  have hval : ∀ f : Pol X la N, δ' (algebraMap (Op X la N) (Kp X la N) (algebraMap (Pol X la N) (Op X la N) f)) =
      algebraMap (Op X la N) (Kp X la N) (algebraMap (Pol X la N) (Op X la N) (MvPolynomial.pderiv p f)) := by
    intro f
    rw [h', hf]
  have hOl : ∀ a : X.Ol la, δ' (algebraMap (X.Ol la) (Kp X la N) a) = 0 := by
    intro a
    have e : algebraMap (X.Ol la) (Kp X la N) a =
        algebraMap (Op X la N) (Kp X la N) (algebraMap (Pol X la N) (Op X la N) (MvPolynomial.C a)) := by
      rw [IsScalarTower.algebraMap_apply (X.Ol la) (Op X la N) (Kp X la N),
        IsScalarTower.algebraMap_apply (X.Ol la) (Pol X la N) (Op X la N), MvPolynomial.algebraMap_eq]
    rw [e, hval, MvPolynomial.pderiv_C, map_zero, map_zero]
  refine ⟨δ', hδ', hval, fun c => ?_⟩
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := X.Ol la) c
  rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  exact der_div_eq_zero hδ' (hOl a) (hOl b)
def dK (p : Idx D j N) : Kp X la N → Kp X la N := Classical.choose (exists_derKp X la N p)
theorem dK_isDer (p : Idx D j N) : IsDer (dK X la N p) := (Classical.choose_spec (exists_derKp X la N p)).1
theorem dK_pol (p : Idx D j N) (f : Pol X la N) :
    dK X la N p (algebraMap (Op X la N) (Kp X la N) (algebraMap (Pol X la N) (Op X la N) f)) =
      algebraMap (Op X la N) (Kp X la N) (algebraMap (Pol X la N) (Op X la N) (MvPolynomial.pderiv p f)) :=
  (Classical.choose_spec (exists_derKp X la N p)).2.1 f
theorem dK_Kl (p : Idx D j N) (c : X.Kl la) : dK X la N p (algebraMap (X.Kl la) (Kp X la N) c) = 0 :=
  (Classical.choose_spec (exists_derKp X la N p)).2.2 c
theorem dK_Tv (p q : Idx D j N) :
    dK X la N p (algebraMap (Op X la N) (Kp X la N) (Tv X la N q)) = if q = p then 1 else 0 := by
  classical
  have := dK_pol X la N p (MvPolynomial.X q)
  rw [MvPolynomial.pderiv_X, Pi.single_apply] at this
  rw [show Tv X la N q = algebraMap (Pol X la N) (Op X la N) (MvPolynomial.X q) from rfl, this]
  split_ifs <;> simp
def dKl (p : Idx D j N) : Kp X la N →ₗ[X.Kl la] Kp X la N where
  toFun := dK X la N p
  map_add' := (dK_isDer X la N p).add
  map_smul' c x := by
    rw [Algebra.smul_def, (dK_isDer X la N p).mul, dK_Kl, mul_zero, add_zero, RingHom.id_apply, Algebra.smul_def]
def dR (p : Idx D j N) : Rp X la N → Rp X la N := fun r =>
  TensorProduct.map (dKl X la N p) (LinearMap.id : X.Vl la →ₗ[X.Kl la] X.Vl la) r
theorem dR_isDer (p : Idx D j N) : IsDer (dR X la N p) :=
  isDer_tensor (dKl X la N p) (dK_isDer X la N p)
theorem dR_algebraMap (p : Idx D j N) (c : Kp X la N) :
    dR X la N p (algebraMap (Kp X la N) (Rp X la N) c) = algebraMap (Kp X la N) (Rp X la N) (dK X la N p c) := by
  show TensorProduct.map (dKl X la N p) LinearMap.id (c ⊗ₜ[X.Kl la] (1 : X.Vl la)) = dK X la N p c ⊗ₜ[X.Kl la] (1 : X.Vl la)
  rw [TensorProduct.map_tmul, LinearMap.id_apply]
  rfl
theorem dR_emb (p : Idx D j N) (F : X.Forms) : dR X la N p (emb X la N F) = 0 := by
  show TensorProduct.map (dKl X la N p) LinearMap.id ((1 : Kp X la N) ⊗ₜ[X.Kl la] ((1 : X.Kl la) ⊗ₜ[B.KO] F)) = 0
  rw [TensorProduct.map_tmul]
  show dK X la N p 1 ⊗ₜ[X.Kl la] _ = 0
  rw [(dK_isDer X la N p).der_one, TensorProduct.zero_tmul]
theorem dR_smul (p : Idx D j N) (c : Kp X la N) (r : Rp X la N) :
    dR X la N p (c • r) = dK X la N p c • r + c • dR X la N p r := by
  rw [Algebra.smul_def, (dR_isDer X la N p).mul, dR_algebraMap, Algebra.smul_def, Algebra.smul_def]
  ring
theorem dR_Vw (p : Idx D j N) (u : WeightFamilies.Wt D j) {r : Rp X la N} (hr : r ∈ Vw X la N u) :
    dR X la N p r ∈ Vw X la N u := by
  induction hr using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨F, rfl⟩ := hx
    rw [dR_emb]
    exact Submodule.zero_mem _
  | zero => rw [(dR_isDer X la N p).der_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [(dR_isDer X la N p).add]; exact Submodule.add_mem _ hx hy
  | smul c x hx0 hx =>
    rw [dR_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx0) (Submodule.smul_mem _ _ hx)
section Sec
variable {X la N} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
theorem dR_sec (l : Fin N) (i : Fin (WeightFamilies.dimY D j + 1)) :
    dR X la N (0, l) (sec X la w i) = if i = 0 then emb X la N (X.inc wL (w l)) else 0 := by
  classical
  unfold sec
  rw [(dR_isDer X la N (0, l)).der_sum]
  simp only [dR_smul, dR_emb, smul_zero, add_zero, dK_Tv, Prod.mk.injEq]
  split_ifs with hi
  · subst hi
    simp
  · simp [hi]
end Sec
section Lw
variable {N} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL) (l : Fin N)
theorem exists_derLw : ∃ δ : Lw X la w → Lw X la w, IsDer δ ∧
    ∀ r, δ (algebraMap (Rp X la N) (Lw X la w) r) = algebraMap (Rp X la N) (Lw X la w) (dR X la N (0, l) r) :=
  IsDer.ofLoc (Submonoid.powers (sec X la w 0)) (fun r => algebraMap (Rp X la N) (Lw X la w) (dR X la N (0, l) r))
    (fun x y => by simp only [(dR_isDer X la N (0, l)).add, map_add])
    (fun x y => by simp only [(dR_isDer X la N (0, l)).mul, map_add, map_mul])
def dL : Lw X la w → Lw X la w := Classical.choose (exists_derLw X la w l)
theorem dL_isDer : IsDer (dL X la w l) := (Classical.choose_spec (exists_derLw X la w l)).1
theorem dL_alg (r : Rp X la N) :
    dL X la w l (algebraMap (Rp X la N) (Lw X la w) r) = algebraMap (Rp X la N) (Lw X la w) (dR X la N (0, l) r) :=
  (Classical.choose_spec (exists_derLw X la w l)).2 r
theorem dL_w0inv : dL X la w l (w0inv X la w) =
    -(w0inv X la w ^ 2 * algebraMap (Rp X la N) (Lw X la w) (emb X la N (X.inc wL (w l)))) := by
  have h := section_mul_inverse_eq_one X la w
  have e1 := (dL_isDer X la w l).mul (algebraMap (Rp X la N) (Lw X la w) (sec X la w 0)) (w0inv X la w)
  rw [h, (dL_isDer X la w l).der_one, dL_alg, dR_sec, if_pos rfl] at e1
  linear_combination (-(w0inv X la w)) * e1 - dL X la w l (w0inv X la w) * h
theorem dL_w0inv_pow (k : ℕ) : dL X la w l (w0inv X la w ^ k) =
    -((k : Lw X la w) * w0inv X la w ^ (k + 1) * algebraMap (Rp X la N) (Lw X la w) (emb X la N (X.inc wL (w l)))) := by
  cases k with
  | zero => simp [(dL_isDer X la w l).der_one]
  | succ k =>
    rw [(dL_isDer X la w l).der_pow_succ, dL_w0inv]
    push_cast
    ring
theorem dL_frac (k : ℕ) (g : Rp X la N) : dL X la w l (frac X la w k g) =
    frac X la w k (dR X la N (0, l) g) - (k : Lw X la w) * frac X la w (k + 1) (emb X la N (X.inc wL (w l)) * g) := by
  rw [frac_apply, frac_apply, frac_apply, (dL_isDer X la w l).mul, dL_w0inv_pow, dL_alg, map_mul]
  ring
theorem mem_Frac0_emb (k : Fin N) :
    frac X la w 1 (emb X la N (X.inc wL (w k))) ∈ Frac0 X la w :=
  Algebra.subset_adjoin (frac_mem_Hfr X la w (by rw [add_zero_weight_one_eq]; exact emb_mem_Vw X la N wL (w k)))
theorem dL_mem {x : Lw X la w} (hx : x ∈ Frac0 X la w) : dL X la w l x ∈ Frac0 X la w := by
  rw [mem_Frac0] at hx ⊢
  obtain ⟨k, g, hg, rfl⟩ := (mem_Hfr X la w).1 hx
  rw [dL_frac]
  refine Submodule.sub_mem _ (frac_mem_Hfr X la w (dR_Vw X la N (0, l) _ hg)) ?_
  rw [← nsmul_eq_mul]
  refine nsmul_mem (frac_mem_Hfr X la w ?_) k
  have := mul_mem_Vw X la N (emb_mem_Vw X la N wL (w l)) hg
  rwa [wadd_addL] at this
def dF : Frac0 X la w → Frac0 X la w := fun x => ⟨dL X la w l x, dL_mem X la w l x.2⟩
def xr (k : Fin N) : Frac0 X la w := ⟨frac X la w 1 (emb X la N (X.inc wL (w k))), mem_Frac0_emb X la w k⟩
end Lw
end Formalism.L2.Pj.GenericSectionMinimum


