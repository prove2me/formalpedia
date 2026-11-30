-- Prove2me | Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T19:03:43.164159+00:00
-- url     : https://prove2.me/theorems/e27fb031-57bc-5b1e-91e4-441166b2d63e
-- title:
--   Sub Mul Right
-- statement:
--   Definitions and structural lemmas for Sub Mul Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SubMulRight.lean

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_6c.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InverseSplitting
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_52.hex_3f.Thm_Formalism_FourierDecayAlt_P_C2x2_lt_mul
import Theorems.hex_ab.hex_62.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_low_mem
import Theorems.hex_52.hex_19.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_reindex_mp
import Theorems.hex_ee.hex_9c.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitM_vconj_mp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_98.hex_12.Thm_Formalism_FourierDecayAlt_P_lower_parabolic_coordinates
import Theorems.hex_79.hex_35.Thm_Formalism_FourierDecayAlt_P_lower_splitting_measurable
import Theorems.hex_ef.hex_3f.Thm_Formalism_FourierDecayAlt_P_lower_triangular_splitting
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val


set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
theorem upper_apply {m : ℕ} (u : G.UT m → ℂ) (i j : Fin m) :
    G.upper u i j = (1 : Matrix (Fin m) (Fin m) ℂ) i j + if h : i < j then u ⟨(i, j), h⟩ else 0 := by
  rfl
theorem utc_upper {m : ℕ} (u : G.UT m → ℂ) : utc (G.upper u) = u := by
  funext q
  obtain ⟨⟨i, j⟩, h⟩ := q
  have h' : i < j := h
  simp only [utc, upper_apply, h', ↓reduceDIte, Matrix.one_apply_ne (ne_of_lt h'), zero_add]
theorem upper_utc {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ} (hM : M ∈ C2.UTset m) : G.upper (utc M) = M := by
  ext i j
  rw [upper_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, Matrix.one_apply_ne (ne_of_lt h), utc]
  · simp [hM.2]
  · simp [not_lt.2 h.le, Matrix.one_apply_ne (ne_of_gt h), hM.1 i j h]
theorem upper_mem {m : ℕ} (u : G.UT m → ℂ) : G.upper u ∈ C2.UTset m := by
  refine ⟨fun i j h => ?_, fun i => ?_⟩
  · rw [upper_apply]
    simp [not_lt.2 h.le, Matrix.one_apply_ne (ne_of_gt h)]
  · rw [upper_apply]
    simp
theorem lowOf_coord {m : ℕ} (p : Fin m × Fin m → Prop) [DecidablePred p] (hp : ∀ q, p q → q.2 < q.1)
    (v : {q : Fin m × Fin m // p q} → ℂ) (q : {q : Fin m × Fin m // p q}) :
    C2.lowOf (fun q : {q : Fin m × Fin m // p q} => q.1) v q.1.1 q.1.2 = v q := by
  have hne : q.1.1 ≠ q.1.2 := (ne_of_lt (hp q.1 q.2)).symm
  simp only [C2.lowOf, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply_ne hne, zero_add, Prod.mk.eta]
  rw [Finset.sum_eq_single q]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (Subtype.ext h)
  · intro h
    exact absurd (Finset.mem_univ q) h
theorem LT_ct {m : ℕ} {L : Matrix (Fin m) (Fin m) ℂ} (hL : L ∈ C2.LTset m) : Lᴴ ∈ C2.UTset m :=
  ⟨fun i j h => by simp [Matrix.conjTranspose_apply, hL.1 j i h], fun i => by simp [hL.2 i]⟩
theorem UT_ct {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ} (hU : U ∈ C2.UTset m) : Uᴴ ∈ C2.LTset m :=
  ⟨fun i j h => by simp [Matrix.conjTranspose_apply, hU.1 j i h], fun i => by simp [hU.2 i]⟩
def swUT {m : ℕ} : G.UT m ≃ C2.Lidx m where
  toFun q := ⟨(q.1.2, q.1.1), q.2⟩
  invFun q := ⟨(q.1.2, q.1.1), q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
def fSp {m : ℕ} (w : Equiv.Perm (Fin m)) (p : (C2.Lstidx w → ℂ) × (C2.LPidx w → ℂ)) : G.UT m → ℂ :=
  utc ((lowS w p.1)ᴴ * (lowP w p.2)ᴴ)
theorem one_ne {m : ℕ} : ∀ a : Fin m, (fun _ => (1 : ℂ)) a ≠ 0 := fun _ => one_ne_zero
theorem lowP_apply' {m : ℕ} (w : Equiv.Perm (Fin m)) (y : C2.LPidx w → ℂ) (i j : Fin m) :
    lowP w y i j = (1 : Matrix (Fin m) (Fin m) ℂ) i j +
      if h : j < i ∧ w.symm j < w.symm i then y ⟨(i, j), h⟩ else 0 := by
  simp only [lowP, C2.lowOf, Matrix.add_apply, Matrix.of_apply]
  congr 1
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(i, j), h⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro hh
      exact hb (Subtype.ext hh)
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  · refine Finset.sum_eq_zero fun q _ => ?_
    rw [if_neg]
    intro hq
    apply h
    have := q.2
    rw [hq] at this
    exact this
theorem lowerUnipotent_mem {m : ℕ} (w : Equiv.Perm (Fin m)) (y : C2.LPidx w → ℂ) :
    lowP w y ∈ C2.LPg (C2.monoP w fun _ => (1 : ℂ)) := by
  have hP : C2.monoP w (fun _ => (1 : ℂ)) = U.wP w.symm := by
    ext i a
    simp [C2.monoP, U.wP, Equiv.symm_apply_eq]
  have hinv : (U.wP w.symm)⁻¹ = U.wP w := by
    rw [Matrix.inv_eq_left_inv]
    ext a b
    simp [U.wP, Matrix.mul_apply, Matrix.one_apply, Equiv.symm_apply_eq]
  have hent : ∀ a b, (U.wP w * lowP w y * U.wP w.symm) a b = lowP w y (w a) (w b) := by
    intro a b
    simp [U.wP, Matrix.mul_apply, Equiv.symm_apply_eq]
  refine ⟨⟨fun i j h => ?_, fun i => ?_⟩, ?_⟩
  · rw [lowP_apply', Matrix.one_apply_ne (ne_of_lt h), dif_neg (fun hh => lt_asymm h hh.1), zero_add]
  · rw [lowP_apply', Matrix.one_apply_eq, dif_neg (fun hh => lt_irrefl _ hh.1), add_zero]
  · rw [hP, hinv]
    refine ⟨fun a b h => ?_, fun a => ?_⟩
    · rw [hent, lowP_apply', Matrix.one_apply_ne (w.injective.ne (ne_of_lt h)),
        dif_neg (fun hh => lt_asymm h (by simpa using hh.2)), zero_add]
    · rw [hent, lowP_apply', Matrix.one_apply_eq, dif_neg (fun hh => lt_irrefl _ hh.1), add_zero]
theorem lowS_mem {m : ℕ} (w : Equiv.Perm (Fin m)) (x : C2.Lstidx w → ℂ) :
    lowS w x ∈ C2.Lstg (C2.monoP w fun _ => (1 : ℂ)) := by
  exact Dx2.Rad.low_mem w (fun _ => 1) one_ne x
theorem mul_mem_UTset {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ} (hA : A ∈ C2.UTset m)
    (hB : B ∈ C2.UTset m) : A * B ∈ C2.UTset m := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · simp only [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rcases lt_or_ge l i with h | h
    · rw [hA.1 i l h, zero_mul]
    · rw [hB.1 l j (lt_of_lt_of_le hij h), mul_zero]
  · simp only [Matrix.mul_apply]
    rw [Finset.sum_eq_single i]
    · rw [hA.2 i, hB.2 i, one_mul]
    · intro l _ hl
      rcases lt_or_gt_of_ne hl with h | h
      · rw [hA.1 i l h, zero_mul]
      · rw [hB.1 l i h, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
theorem prod_UT {m : ℕ} (w : Equiv.Perm (Fin m)) (p : (C2.Lstidx w → ℂ) × (C2.LPidx w → ℂ)) :
    (lowS w p.1)ᴴ * (lowP w p.2)ᴴ ∈ C2.UTset m :=
  mul_mem_UTset (LT_ct (lowS_mem w p.1).1) (LT_ct (lowerUnipotent_mem w p.2).1)
theorem upper_fSp {m : ℕ} (w : Equiv.Perm (Fin m)) (p : (C2.Lstidx w → ℂ) × (C2.LPidx w → ℂ)) :
    G.upper (fSp w p) = (lowS w p.1)ᴴ * (lowP w p.2)ᴴ :=
  upper_utc (prod_UT w p)
theorem fSp_eq {m : ℕ} (w : Equiv.Perm (Fin m)) :
    fSp w = (fun l : G.UT m → ℂ => star l) ∘ (fun (y : C2.Lidx m → ℂ) (i : G.UT m) => y (swUT i)) ∘
      (fun p : (C2.LPidx w → ℂ) × (C2.Lstidx w → ℂ) => fun q : C2.Lidx m =>
        (C2.lowOf (fun q : C2.LPidx w => q.1) p.1 * C2.lowOf (fun q : C2.Lstidx w => q.1) p.2) q.1.1 q.1.2) ∘
      Prod.swap := by
  funext p i
  show ((lowS w p.1)ᴴ * (lowP w p.2)ᴴ) i.1.1 i.1.2 =
    star ((C2.lowOf (fun q : C2.LPidx w => q.1) p.2 * C2.lowOf (fun q : C2.Lstidx w => q.1) p.1) i.1.2 i.1.1)
  rw [← Matrix.conjTranspose_mul, Matrix.conjTranspose_apply]
  rfl
theorem fSp_mp {m : ℕ} (w : Equiv.Perm (Fin m)) : MeasurePreserving (fSp w) volume volume := by
  rw [fSp_eq]
  exact Dx2.SplitM.vconj_mp.comp ((Dx2.SL.reindex_mp swUT).comp
    ((lower_splitting_measurable m w).comp (Measure.measurePreserving_swap)))
theorem fSp_inj {m : ℕ} (w : Equiv.Perm (Fin m)) : Function.Injective (fSp w) := by
  intro p p' h
  have h1 := congrArg G.upper h
  rw [upper_fSp, upper_fSp, ← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul] at h1
  have h2 := Matrix.conjTranspose_injective h1
  have hP : C2.IsMonomial (C2.monoP w fun _ => (1 : ℂ)) := ⟨w, _, one_ne, rfl⟩
  have hl : lowP w p.2 * lowS w p.1 ∈ C2.LTset m := C2x2.lt_mul (lowerUnipotent_mem w p.2).1 (lowS_mem w p.1).1
  obtain ⟨q, _, hq⟩ := lower_triangular_splitting m _ hP _ hl
  have e1 := hq (lowP w p.2, lowS w p.1) ⟨lowerUnipotent_mem w p.2, lowS_mem w p.1, rfl⟩
  have e2 := hq (lowP w p'.2, lowS w p'.1) ⟨lowerUnipotent_mem w p'.2, lowS_mem w p'.1, h2⟩
  have hy : lowP w p.2 = lowP w p'.2 := by rw [← e2] at e1; exact congrArg Prod.fst e1
  have hx : lowS w p.1 = lowS w p'.1 := by rw [← e2] at e1; exact congrArg Prod.snd e1
  refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
  · have := congrFun (congrFun hx q.1.1) q.1.2
    simp only [lowS] at this
    rwa [lowOf_coord _ (fun q h => h.1), lowOf_coord _ (fun q h => h.1)] at this
  · have := congrFun (congrFun hy q.1.1) q.1.2
    simp only [lowP] at this
    rwa [lowOf_coord _ (fun q h => h.1), lowOf_coord _ (fun q h => h.1)] at this
theorem fSp_surj {m : ℕ} (w : Equiv.Perm (Fin m)) : Function.Surjective (fSp w) := by
  intro u
  have hP : C2.IsMonomial (C2.monoP w fun _ => (1 : ℂ)) := ⟨w, _, one_ne, rfl⟩
  obtain ⟨q, ⟨hq1, hq2, hq⟩, _⟩ := lower_triangular_splitting m _ hP _ (UT_ct (upper_mem u))
  rw [← (lower_parabolic_coordinates m w _ one_ne).1] at hq1
  rw [← (lower_parabolic_coordinates m w _ one_ne).2] at hq2
  obtain ⟨y, hy⟩ := hq1
  obtain ⟨x, hx⟩ := hq2
  refine ⟨(x, y), ?_⟩
  have : (lowS w x)ᴴ * (lowP w y)ᴴ = G.upper u := by
    rw [← Matrix.conjTranspose_mul]
    show (C2.lowOf (fun q : C2.LPidx w => q.1) y * C2.lowOf (fun q : C2.Lstidx w => q.1) x)ᴴ = _
    rw [hy, hx, ← hq, Matrix.conjTranspose_conjTranspose]
  simp only [fSp]; rw [this, utc_upper]
def eSp {m : ℕ} (w : Equiv.Perm (Fin m)) : ((C2.Lstidx w → ℂ) × (C2.LPidx w → ℂ)) ≃ᵐ (G.UT m → ℂ) where
  toEquiv := Equiv.ofBijective (fSp w) ⟨fSp_inj w, fSp_surj w⟩
  measurable_toFun := (fSp_mp w).measurable
  measurable_invFun := by
    intro s hs
    have hemb : MeasurableEmbedding (fSp w) := (fSp_mp w).measurable.measurableEmbedding (fSp_inj w)
    rw [← Equiv.image_eq_preimage_symm]
    exact hemb.measurableSet_image.2 hs
section cell
variable {m : ℕ} (σ : Equiv.Perm (Fin m))
def iota : C2.LPidx σ.symm ≃ U.LW σ where
  toFun q := ⟨(σ q.1.1, σ q.1.2), by
    obtain ⟨⟨i, j⟩, h1, h2⟩ := q
    simp only [Equiv.symm_symm] at h2
    exact ⟨h2, by simpa using h1⟩⟩
  invFun l := ⟨(σ.symm l.1.1, σ.symm l.1.2), by
    obtain ⟨⟨a, b⟩, h1, h2⟩ := l
    simp only [Equiv.symm_symm, Equiv.apply_symm_apply]
    exact ⟨h2, h1⟩⟩
  left_inv q := by ext <;> simp
  right_inv l := by ext <;> simp
end cell
end
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration
end Formalism.FourierDecayAlt.P.StabilizerDisintegration


