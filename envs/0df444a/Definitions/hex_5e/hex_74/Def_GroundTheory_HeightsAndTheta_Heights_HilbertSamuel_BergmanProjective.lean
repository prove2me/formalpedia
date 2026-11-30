-- Prove2me | Definitions.hex_5e.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanProjective
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanProjective
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T05:48:51.620968+00:00
-- url     : https://prove2.me/theorems/5e74e61b-cf3c-4ccf-b54f-9225f462b503
-- title:
--   Bergman Projective
-- statement:
--   Definitions and structural lemmas for Bergman Projective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/BergmanProjective.lean

import Mathlib
import Definitions.hex_17.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanObjects
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
import Definitions.hex_4d.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyTransition
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_a8.hex_54.Thm_P2M_GroundTheory_Heights__Heights_CP_chartVec_transition_96cedf693a23
import Theorems.hex_10.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_CP_continuous_conj_d9f653ebea3f
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_f5.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_ProjTopology_continuous_iff_987b241a3e2f
import Theorems.hex_14.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_normSq2_pos_5a882eb0f096
import Theorems.hex_b0.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_normSq2_smul_b650de4bd303
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights
  GroundTheory.Heights₂.Heights.CP
open scoped ComplexConjugate ENNReal ContDiff Matrix
noncomputable section
variable {N : ℕ}
namespace ProjFS
lemma analyticAt_chartVec_apply (i m : Fin (N + 1)) (z : Fin N → ℂ) :
    AnalyticAt ℂ (fun w : Fin N → ℂ => chartVec i w m) z := by
  obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i m
  · simp only [chartVec_self]; exact analyticAt_const
  · simp only [chartVec_succAbove]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) k).analyticAt z
lemma eventually_chartVec_ne {i m : Fin (N + 1)} {z : Fin N → ℂ} (h : chartVec i z m ≠ 0) :
    ∀ᶠ w in 𝓝 z, chartVec i w m ≠ 0 :=
  (analyticAt_chartVec_apply i m z).continuousAt.eventually_ne h
lemma analyticAt_transition (i j : Fin (N + 1)) {z : Fin N → ℂ} (hz : chartVec i z j ≠ 0) :
    AnalyticAt ℂ (transition i j) z := by
  have : transition (N := N) i j = fun w k => chartVec i w (j.succAbove k) / chartVec i w j := by
    funext w k; rfl
  rw [this, analyticAt_pi_iff]
  intro k
  exact (analyticAt_chartVec_apply i _ z).div (analyticAt_chartVec_apply i j z) hz
lemma chartVec_chartCoord_chartInv {m j : Fin (N + 1)} {z : Fin N → ℂ} (hz : chartVec m z j ≠ 0) :
    chartVec j (chartCoord j (chartInv m z)) = (chartVec m z j)⁻¹ • chartVec m z :=
  chartVec_transition m j hz
lemma mem_chartDomain_iff {j k : Fin (N + 1)} {x : CP N} (hx : x ∈ chartDomain j) :
    x ∈ chartDomain k ↔ chartVec j (chartCoord j x) k ≠ 0 := by
  conv_lhs => rw [← chartInv_chartCoord j hx]
  rfl
lemma chartVec_chartCoord_of_mem {j k : Fin (N + 1)} {x : CP N} (hx : x ∈ chartDomain j)
    (hk : x ∈ chartDomain k) :
    chartVec k (chartCoord k x) =
      (chartVec j (chartCoord j x) k)⁻¹ • chartVec j (chartCoord j x) := by
  have h := (mem_chartDomain_iff hx).1 hk
  conv_lhs => rw [← chartInv_chartCoord j hx]
  exact chartVec_chartCoord_chartInv h
end ProjFS
open ProjFS
def projAtlas (N : ℕ) : FinHolAtlas N (CP N) where
  n := N + 1
  chart := chart
  cover := exists_mem_chartDomain
  holo j k := fun _z hz => analyticAt_transition j k hz.2
def tautologicalTransition (j k : Fin (N + 1)) (x : CP N) : ℂ := chartVec j (chartCoord j x) k
def tautologicalLineBundle (N : ℕ) : HolLineBundle (projAtlas N) where
  g := tautologicalTransition
  holo (j k m : Fin (N + 1)) := by
    intro z hz
    have hj : chartVec m z j ≠ 0 := hz.2.1
    have hk : chartVec m z k ≠ 0 := hz.2.2
    refine ((analyticAt_chartVec_apply m k z).div (analyticAt_chartVec_apply m j z) hj).congr ?_
    filter_upwards [eventually_chartVec_ne hj] with w hw
    change chartVec m w k / chartVec m w j = chartVec j (chartCoord j (chartInv m w)) k
    rw [chartVec_chartCoord_chartInv hw, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  ne_zero (j k : Fin (N + 1)) x hx := (mem_chartDomain_iff hx.1).1 hx.2
  cocycle (j k l : Fin (N + 1)) x hx := by
    have hk := (mem_chartDomain_iff hx.1.1).1 hx.1.2
    change chartVec j (chartCoord j x) l =
      chartVec j (chartCoord j x) k * chartVec k (chartCoord k x) l
    rw [chartVec_chartCoord_of_mem hx.1.1 hx.1.2, Pi.smul_apply, smul_eq_mul]
    field_simp
def fsPhi (j : Fin (N + 1)) (x : CP N) : ℝ := Real.log (normSq2 (chartVec j (chartCoord j x)))
lemma contDiff_normSq2_chartVec (m : Fin (N + 1)) :
    ContDiff ℝ ∞ (fun z : Fin N → ℂ => normSq2 (chartVec m z)) := by
  unfold normSq2
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_chartVec_apply ℝ m i)
def fsWeight (N : ℕ) : Weight (tautologicalLineBundle N) where
  φ := fsPhi
  smooth (j m : Fin (N + 1)) := by
    have hF : ContDiffOn ℝ ∞ (fun z : Fin N → ℂ =>
        Real.log ((‖chartVec m z j‖ ^ 2)⁻¹ * normSq2 (chartVec m z)))
        {z | chartVec m z j ≠ 0} := by
      refine ContDiffOn.log ?_ ?_
      · refine ContDiffOn.mul ?_ (contDiff_normSq2_chartVec m).contDiffOn
        refine ContDiffOn.inv ((contDiff_norm_sq ℝ).comp
          (contDiff_chartVec_apply ℝ m j)).contDiffOn ?_
        intro z hz; exact pow_ne_zero _ (norm_ne_zero_iff.2 hz)
      · intro z hz
        have h1 : 0 < ‖chartVec m z j‖ := norm_pos_iff.2 hz
        have h2 := normSq2_pos (chartVec_ne_zero m z)
        positivity
    refine (hF.mono fun z hz => hz.2).congr fun z hz => ?_
    have hz' : chartVec m z j ≠ 0 := hz.2
    change Real.log (normSq2 (chartVec j (chartCoord j (chartInv m z)))) = _
    rw [chartVec_chartCoord_chartInv hz', normSq2_smul, norm_inv, inv_pow]
  compat (j k : Fin (N + 1)) x hx := by
    have hk := (mem_chartDomain_iff hx.1).1 hx.2
    change Real.log (normSq2 (chartVec j (chartCoord j x))) =
      Real.log (normSq2 (chartVec k (chartCoord k x))) +
        Real.log (‖chartVec j (chartCoord j x) k‖ ^ 2)
    rw [chartVec_chartCoord_of_mem hx.1 hx.2, normSq2_smul, norm_inv]
    have hN := normSq2_pos (chartVec_ne_zero j (chartCoord j x))
    have hc : 0 < ‖chartVec j (chartCoord j x) k‖ := norm_pos_iff.2 hk
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
def projMatrix : CP N → (Fin (N + 1) → Fin (N + 1) → ℂ) :=
  Projectivization.lift
    (fun v : {v : Fin (N + 1) → ℂ // v ≠ 0} => fun i j => v.1 i * conj (v.1 j) / ((normSq2 v.1 : ℝ) : ℂ))
    (by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ t rfl
      have ht : t ≠ 0 := by rintro rfl; simp at ha
      have hb2 : ((normSq2 b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (normSq2_pos hb).ne'
      have htc : conj t ≠ 0 := (map_ne_zero _).2 ht
      funext i j
      simp only [Pi.smul_apply, smul_eq_mul, normSq2_smul, map_mul]
      rw [show ((‖t‖ ^ 2 * normSq2 b : ℝ) : ℂ) = t * conj t * ((normSq2 b : ℝ) : ℂ) by
        rw [Complex.mul_conj']; push_cast; ring]
      field_simp)
lemma continuous_projMatrix : Continuous (projMatrix (N := N)) := by
  rw [ProjTopology.continuous_iff]
  have h : projMatrix (N := N) ∘ Projectivization.mk' ℂ = fun v : {v : Fin (N + 1) → ℂ // v ≠ 0} =>
      fun i j => v.1 i * conj (v.1 j) / ((normSq2 v.1 : ℝ) : ℂ) := by
    funext v; rfl
  rw [h]
  have hn : Continuous fun v : {v : Fin (N + 1) → ℂ // v ≠ 0} => ((normSq2 v.1 : ℝ) : ℂ) := by
    unfold normSq2
    exact Complex.continuous_ofReal.comp (continuous_finset_sum _ fun m _ =>
      (continuous_norm.comp ((continuous_apply m).comp continuous_subtype_val)).pow 2)
  refine continuous_pi fun i => continuous_pi fun j => ?_
  refine Continuous.div (((continuous_apply i).comp continuous_subtype_val).mul
    (Complex.continuous_conj.comp ((continuous_apply j).comp continuous_subtype_val))) hn fun v => ?_
  exact_mod_cast (normSq2_pos v.2).ne'
lemma projMatrix_injective : Function.Injective (projMatrix (N := N)) := by
  intro x y hxy
  induction x using Projectivization.ind with
  | h v hv =>
  induction y using Projectivization.ind with
  | h w hw =>
  have e : ∀ i j, v i * conj (v j) / ((normSq2 v : ℝ) : ℂ) =
      w i * conj (w j) / ((normSq2 w : ℝ) : ℂ) := fun i j => congr_fun (congr_fun hxy i) j
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  have hv2 : ((normSq2 v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (normSq2_pos hv).ne'
  have hw2 : ((normSq2 w : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (normSq2_pos hw).ne'
  have hvj : conj (v j) ≠ 0 := (map_ne_zero _).2 hj
  have hwj : w j ≠ 0 := by
    intro h0
    have h1 := e j j
    rw [h0, zero_mul, zero_div, div_eq_zero_iff] at h1
    rcases h1 with h1 | h1
    · exact hj (by simpa [hvj] using h1)
    · exact hv2 h1
  have hwjc : conj (w j) ≠ 0 := (map_ne_zero _).2 hwj
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 ((conj (w j) * ((normSq2 v : ℝ) : ℂ)) / (conj (v j) * ((normSq2 w : ℝ) : ℂ)))
    (div_ne_zero (mul_ne_zero hwjc hv2) (mul_ne_zero hvj hw2)), ?_⟩
  funext i
  have ei := e i j
  rw [div_eq_div_iff hv2 hw2] at ei
  simp only [Units.smul_mk0, Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hvj hw2)]
  linear_combination (-1 : ℂ) * ei
instance (N : ℕ) : T2Space (CP N) :=
  T2Space.of_injective_continuous projMatrix_injective continuous_projMatrix
namespace ProjFS
def logPot (z : Fin N → ℂ) : ℝ := Real.log (1 + normSqSum z)
lemma dNormSqSum_apply (a b : Fin N → ℂ) :
    dNormSqSum a b = ∑ m, 2 * (b m * conj (a m)).re := by
  simp [dNormSqSum, Complex.inner, mul_add]
def dNCLM : (Fin N → ℂ) →L[ℝ] ((Fin N → ℂ) →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := dNormSqSum
      map_add' := fun a b => by
        ext v
        simp only [dNormSqSum_apply, ContinuousLinearMap.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [Pi.add_apply, map_add, mul_add, Complex.add_re]
      map_smul' := fun c a => by
        ext v
        simp only [dNormSqSum_apply, ContinuousLinearMap.smul_apply, RingHom.id_apply,
          smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
        rw [show v m * ((c : ℂ) * conj (a m)) = (c : ℂ) * (v m * conj (a m)) by ring,
          Complex.re_ofReal_mul]
        ring }
end ProjFS
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


