-- Prove2me | Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
-- name    : GroundTheory_PAdicHodge_WAFracAnn
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-30T16:18:27.208567+00:00
-- url     : https://prove2.me/theorems/77185de4-de15-5680-b1df-d733f8752108
-- title:
--   WAFrac Ann
-- statement:
--   Definitions and structural lemmas for WAFrac Ann, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracAnn.lean

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Theorems.hex_cf.hex_6d.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le_max
import Theorems.hex_3c.hex_c5.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_nonneg
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_c7.hex_fc.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_gaussNorm_coeffB_toB
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRad
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRadRoot
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
namespace TeichLift
open Laurent Filter Topology UniformSpace Uniformity
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  (ρ0 : Set.Ioo (0 : ℝ) 1) (σ0 : Set.Ioc (0 : ℝ) ρ0)
def annSeminorm : RingSeminorm (T.Econ ρ0) where
  toFun b := max (T.gaussSeminorm ρ0 σ0 b) (T.gaussSeminorm ρ0 (topRad ρ0) b)
  map_zero' := by simp
  add_le' a b := max_le
    (((T.gaussSeminorm ρ0 σ0).add_le' a b).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    (((T.gaussSeminorm ρ0 (topRad ρ0)).add_le' a b).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _)))
  neg' a := by simp only [map_neg_eq_map]
  mul_le' a b := by
    have h0 : ∀ (f : RingSeminorm (T.Econ ρ0)) (x : T.Econ ρ0), 0 ≤ f x := fun f x => apply_nonneg f x
    refine max_le (((T.gaussSeminorm ρ0 σ0).mul_le' a b).trans ?_)
      (((T.gaussSeminorm ρ0 (topRad ρ0)).mul_le' a b).trans ?_)
    · exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (h0 _ _) ((h0 _ _).trans (le_max_left _ _))
    · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (h0 _ _) ((h0 _ _).trans (le_max_left _ _))
theorem annSeminorm_apply (b : T.Econ ρ0) :
    T.annSeminorm ρ0 σ0 b = max (gaussNorm (T.coeffB b) σ0) (gaussNorm (T.coeffB b) ρ0) := rfl
abbrev AnnRad := Set.Icc ((σ0 : ℝ)) (ρ0 : ℝ)
variable {ρ0 σ0} in

def annIoc (r : AnnRad ρ0 σ0) : Set.Ioc (0 : ℝ) ρ0 := ⟨r, σ0.2.1.trans_le r.2.1, r.2.2⟩
def annIn : AnnRad ρ0 σ0 := ⟨σ0, le_rfl, σ0.2.2⟩
def annOut : AnnRad ρ0 σ0 := ⟨ρ0, σ0.2.2, le_rfl⟩
@[simp] theorem coe_annIn : ((annIn ρ0 σ0 : AnnRad ρ0 σ0) : ℝ) = σ0 := rfl
@[simp] theorem coe_annOut : ((annOut ρ0 σ0 : AnnRad ρ0 σ0) : ℝ) = ρ0 := rfl
variable {ρ0 σ0} in

theorem gaussNorm_le_annSeminorm (b : T.Econ ρ0) (r : AnnRad ρ0 σ0) :
    gaussNorm (T.coeffB b) r ≤ T.annSeminorm ρ0 σ0 b :=
  gaussNorm_le_max σ0.2.1 r.2.1 r.2.2 (T.convergesAt_rad ρ0 b σ0) (T.convergesAt_rad ρ0 b (topRad ρ0))
@[nolint unusedArguments]
def AnnCore (_σ0 : Set.Ioc (0 : ℝ) ρ0) : Type _ := T.Econ ρ0
instance : CommRing (T.AnnCore ρ0 σ0) := inferInstanceAs (CommRing (T.Econ ρ0))
instance : PseudoMetricSpace (T.AnnCore ρ0 σ0) :=
  (T.annSeminorm ρ0 σ0).toSeminormedRing.toPseudoMetricSpace
instance : IsUniformAddGroup (T.AnnCore ρ0 σ0) :=
  (T.annSeminorm ρ0 σ0).toAddGroupSeminorm.toSeminormedAddCommGroup.to_isUniformAddGroup
instance : IsTopologicalRing (T.AnnCore ρ0 σ0) := by
  have : ContinuousMul (T.AnnCore ρ0 σ0) :=
    @NonUnitalSeminormedRing.toContinuousMul _
      (T.annSeminorm ρ0 σ0).toSeminormedRing.toNonUnitalSeminormedRing
  exact {}
abbrev Ann := UniformSpace.Completion (T.AnnCore ρ0 σ0)
def coreOf : T.Econ ρ0 →+* T.AnnCore ρ0 σ0 := RingHom.id (T.Econ ρ0)
def coreVal (b : T.AnnCore ρ0 σ0) : T.B := ((show T.Econ ρ0 from b) : T.B)
variable {ρ0 σ0}
theorem convergesAt_coreVal (b : T.AnnCore ρ0 σ0) (r : AnnRad ρ0 σ0) :
    ConvergesAt (T.coeffB (T.coreVal ρ0 σ0 b)) r :=
  T.convergesAt_rad ρ0 (show T.Econ ρ0 from b) (annIoc r)
theorem dist_annCore (a b : T.AnnCore ρ0 σ0) :
    dist a b = max (gaussNorm (T.coeffB (T.coreVal ρ0 σ0 (a - b))) σ0)
      (gaussNorm (T.coeffB (T.coreVal ρ0 σ0 (a - b))) ρ0) := by
  change T.annSeminorm ρ0 σ0 (-(show T.Econ ρ0 from a) + (show T.Econ ρ0 from b)) = _
  rw [neg_add_eq_sub, ← neg_sub, map_neg_eq_map, annSeminorm_apply]
  rfl
def coeAnn : T.Econ ρ0 →+* T.Ann ρ0 σ0 := (Completion.coeRingHom).comp (T.coreOf ρ0 σ0)
theorem gaussNorm_coreVal_le (b : T.AnnCore ρ0 σ0) (r : AnnRad ρ0 σ0) :
    gaussNorm (T.coeffB (T.coreVal ρ0 σ0 b)) r ≤
      max (gaussNorm (T.coeffB (T.coreVal ρ0 σ0 b)) σ0) (gaussNorm (T.coeffB (T.coreVal ρ0 σ0 b)) ρ0) :=
  T.gaussNorm_le_annSeminorm (show T.Econ ρ0 from b) r
theorem gaussNorm_coreVal_nonneg (b : T.AnnCore ρ0 σ0) (r : AnnRad ρ0 σ0) :
    0 ≤ gaussNorm (T.coeffB (T.coreVal ρ0 σ0 b)) r :=
  gaussNorm_nonneg (σ0.2.1.trans_le r.2.1)
variable (ρ0 σ0) in

def annNorm (r : AnnRad ρ0 σ0) (x : T.Ann ρ0 σ0) : ℝ :=
  Completion.extension (fun b : T.AnnCore ρ0 σ0 => gaussNorm (T.coeffB (T.coreVal ρ0 σ0 b)) r) x
theorem gaussNorm_mem_uniformity (ρ : Set.Ioc (0 : ℝ) ρ0) {ε : ℝ} (hε : 0 < ε) :
    {x : T.Econ ρ0 × T.Econ ρ0 | gaussNorm (T.coeffB ((x.1 : T.B) - x.2)) ρ < ε} ∈ 𝓤 (T.Econ ρ0) := by
  have hU : {x : T.Econ ρ0 × T.Econ ρ0 |
      @dist _ (T.gaussSeminorm ρ0 ρ).toSeminormedRing.toPseudoMetricSpace.toDist x.1 x.2 < ε} ∈
      @uniformity _ (T.uniformAt ρ0 ρ) :=
    @Metric.dist_mem_uniformity _ (T.gaussSeminorm ρ0 ρ).toSeminormedRing.toPseudoMetricSpace ε hε
  have hiInf : uniformity (T.Econ ρ0) = ⨅ ρ, @uniformity _ (T.uniformAt ρ0 ρ) := iInf_uniformity
  rw [hiInf]
  refine Filter.mem_iInf_of_mem ρ (Filter.mem_of_superset hU fun x hx => ?_)
  change gaussNorm _ _ < ε
  change @dist _ (T.gaussSeminorm ρ0 ρ).toSeminormedRing.toPseudoMetricSpace.toDist x.1 x.2 < ε at hx
  rwa [dist_uniformAt'] at hx
variable (ρ0 σ0) in
theorem uniformContinuous_coreOf : UniformContinuous (T.coreOf ρ0 σ0) := by
  refine Metric.uniformity_basis_dist.tendsto_right_iff.2 fun ε hε => ?_
  filter_upwards [T.gaussNorm_mem_uniformity σ0 hε, T.gaussNorm_mem_uniformity (topRad ρ0) hε] with x h1 h2
  rw [dist_annCore]
  exact max_lt h1 h2
variable (ρ0 σ0) in

def toAnn : T.RobbaExt ρ0 →+* T.Ann ρ0 σ0 :=
  Completion.mapRingHom (T.coreOf ρ0 σ0) (T.uniformContinuous_coreOf ρ0 σ0).continuous
section Res
variable {ρ1 : Set.Ioo (0 : ℝ) 1} (σ1 : Set.Ioc (0 : ℝ) ρ1) (h : (ρ1 : ℝ) ≤ ρ0)
variable {σ1} in

def annRadOf (hσ : (σ0 : ℝ) ≤ σ1) (r : AnnRad ρ1 σ1) : AnnRad ρ0 σ0 :=
  ⟨r, hσ.trans r.2.1, r.2.2.trans h⟩
def coreIncl : T.AnnCore ρ0 σ0 →+* T.AnnCore ρ1 σ1 := T.incl h
theorem coreVal_coreIncl (b : T.AnnCore ρ0 σ0) :
    T.coreVal ρ1 σ1 (T.coreIncl σ1 h b) = T.coreVal ρ0 σ0 b := rfl
variable {σ1} in
theorem dist_coreIncl_le (hσ : (σ0 : ℝ) ≤ σ1) (a b : T.AnnCore ρ0 σ0) :
    dist (T.coreIncl σ1 h a) (T.coreIncl σ1 h b) ≤ dist a b := by
  rw [dist_annCore (a := T.coreIncl σ1 h a), dist_annCore (a := a), ← map_sub, coreVal_coreIncl]
  exact max_le (T.gaussNorm_coreVal_le (a - b) (annRadOf h hσ (annIn ρ1 σ1)))
    (T.gaussNorm_coreVal_le (a - b) (annRadOf h hσ (annOut ρ1 σ1)))
variable {σ1} in
theorem uniformContinuous_coreIncl (hσ : (σ0 : ℝ) ≤ σ1) :
    UniformContinuous (T.coreIncl (σ0 := σ0) σ1 h) :=
  LipschitzWith.uniformContinuous (K := 1) (LipschitzWith.of_dist_le_mul fun a b => by
    rw [NNReal.coe_one, one_mul]; exact T.dist_coreIncl_le h hσ a b)
variable {σ1} in

def annRes (hσ : (σ0 : ℝ) ≤ σ1) : T.Ann ρ0 σ0 →+* T.Ann ρ1 σ1 :=
  Completion.mapRingHom (T.coreIncl σ1 h) (T.uniformContinuous_coreIncl h hσ).continuous
variable {σ1} (hσ : (σ0 : ℝ) ≤ σ1)
end Res
theorem max_pow_eq_pow_max {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    max (a ^ n) (b ^ n) = max a b ^ n := by
  rcases le_total a b with hab | hab
  · rw [max_eq_right hab, max_eq_right (pow_le_pow_left₀ ha hab n)]
  · rw [max_eq_left hab, max_eq_left (pow_le_pow_left₀ hb hab n)]
namespace TeichFrob
variable {T} (F : T.TeichFrob)
def annPowRad (r : AnnRad ρ0 σ0) : AnnRad (F.powRadius ρ0) (F.powRad σ0) :=
  ⟨(r : ℝ) ^ p ^ F.a, pow_le_pow_left₀ σ0.2.1.le r.2.1 _, pow_le_pow_left₀ (σ0.2.1.trans_le r.2.1).le r.2.2 _⟩
@[simp] theorem coe_annPowRad (r : AnnRad ρ0 σ0) :
    ((F.annPowRad r : AnnRad (F.powRadius ρ0) (F.powRad σ0)) : ℝ) = (r : ℝ) ^ p ^ F.a := rfl
def coreFrob : T.AnnCore ρ0 σ0 →+* T.AnnCore (F.powRadius ρ0) (F.powRad σ0) := F.econFrob ρ0
theorem coreVal_coreFrob (b : T.AnnCore ρ0 σ0) :
    T.coreVal _ _ (F.coreFrob b) = F.toB (T.coreVal ρ0 σ0 b) := rfl
theorem gaussNorm_coreFrob (b : T.AnnCore ρ0 σ0) (r : AnnRad ρ0 σ0) :
    gaussNorm (T.coeffB (T.coreVal _ _ (F.coreFrob b))) (F.annPowRad r) =
      gaussNorm (T.coeffB (T.coreVal ρ0 σ0 b)) r ^ p ^ F.a := by
  rw [coreVal_coreFrob, coe_annPowRad]
  exact F.gaussNorm_toB_pow (σ0.2.1.trans_le r.2.1) (r.2.2.trans_lt ρ0.2.2) (T.convergesAt_coreVal b r)
theorem dist_coreFrob (a b : T.AnnCore ρ0 σ0) :
    dist (F.coreFrob a) (F.coreFrob b) = dist a b ^ p ^ F.a := by
  rw [dist_annCore, dist_annCore, ← map_sub]
  have e1 := F.gaussNorm_coreFrob (a - b) (annIn ρ0 σ0)
  have e2 := F.gaussNorm_coreFrob (a - b) (annOut ρ0 σ0)
  have h1 : ((F.powRad σ0 : Set.Ioc (0 : ℝ) (F.powRadius ρ0)) : ℝ) = (F.annPowRad (annIn ρ0 σ0) : ℝ) :=
    rfl
  have h2 : ((F.powRadius ρ0 : Set.Ioo (0 : ℝ) 1) : ℝ) = (F.annPowRad (annOut ρ0 σ0) : ℝ) := rfl
  rw [coe_annIn] at e1
  rw [coe_annOut] at e2
  rw [h1, h2, e1, e2]
  exact max_pow_eq_pow_max (T.gaussNorm_coreVal_nonneg _ (annIn ρ0 σ0)) (T.gaussNorm_coreVal_nonneg _ (annOut ρ0 σ0)) _
theorem uniformContinuous_coreFrob : UniformContinuous (F.coreFrob (ρ0 := ρ0) (σ0 := σ0)) := by
  refine Metric.uniformContinuous_iff.2 fun ε hε => ⟨min 1 ε, lt_min one_pos hε, fun {a b} hab => ?_⟩
  rw [F.dist_coreFrob]
  have h0 : 0 ≤ dist a b := dist_nonneg
  have h1 : dist a b ≤ 1 := hab.le.trans (min_le_left _ _)
  exact (pow_le_of_le_one h0 h1 (pow_ne_zero _ hp.out.ne_zero)).trans_lt (hab.trans_le (min_le_right _ _))
def annFrob : T.Ann ρ0 σ0 →+* T.Ann (F.powRadius ρ0) (F.powRad σ0) :=
  Completion.mapRingHom F.coreFrob F.uniformContinuous_coreFrob.continuous
end TeichFrob
namespace TeichIso
variable {T} (G : T.TeichIso)
def coreMap : T.AnnCore ρ0 σ0 →+* T.AnnCore ρ0 σ0 := G.econMap ρ0
theorem coreVal_coreMap (b : T.AnnCore ρ0 σ0) : T.coreVal ρ0 σ0 (G.coreMap b) = G.toB (T.coreVal ρ0 σ0 b) :=
  rfl
theorem dist_coreMap (a b : T.AnnCore ρ0 σ0) : dist (G.coreMap a) (G.coreMap b) = dist a b := by
  rw [dist_annCore, dist_annCore, ← map_sub, coreVal_coreMap, G.gaussNorm_coeffB_toB,
    G.gaussNorm_coeffB_toB]
theorem uniformContinuous_coreMap : UniformContinuous (G.coreMap (ρ0 := ρ0) (σ0 := σ0)) :=
  LipschitzWith.uniformContinuous (K := 1) (LipschitzWith.of_dist_le_mul fun a b => by
    rw [NNReal.coe_one, one_mul, G.dist_coreMap])
def annMap : T.Ann ρ0 σ0 →+* T.Ann ρ0 σ0 :=
  Completion.mapRingHom G.coreMap G.uniformContinuous_coreMap.continuous
end TeichIso
end TeichLift
end GroundTheory.PAdicHodge


