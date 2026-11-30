-- Prove2me | solution 1 for BrickworkPorterThomas.Convergence.twirl_gap_contraction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:49:37.503639+00:00
-- url     : https://prove2.me/submissions/c5fee339-ccfc-4a51-8da4-7296ad3a3723

import Mathlib
import Definitions.hex_0e.hex_d4.Def_BrickworkPorterThomas_Convergence_Circuit
import Theorems.hex_54.hex_d1.Thm_ConstGapCircuits_brickwork_unitary_gap
import Theorems.hex_26.hex_4e.Thm_ConstGapCircuits_CG_invariantProjector_spec
import Theorems.hex_84.hex_67.Thm_ConstGapCircuits_CG_localUnitary_commute
import Theorems.hex_40.hex_67.Thm_ConstGapCircuits_CG_moment_measureProduct
import Theorems.hex_16.hex_c0.Thm_ConstGapCircuits_CG_projector_le_of_fixed
import Theorems.hex_fe.hex_49.Thm_ConstGapCircuits_CG_subgroupProjector_commute
import Theorems.hex_a8.hex_ba.Thm_ConstGapCircuits_CG_subgroupProjector_spec
open BrickworkPorterThomas.Convergence MeasureTheory
open scoped ComplexConjugate Matrix
noncomputable section
namespace BPT_F5G
section Alg
variable {N : ℕ} (k : ℕ)
abbrev Idx (N k : ℕ) := (Fin k → Bits N) × (Fin k → Bits N)
def rep (U : QMat N) : Matrix (Idx N k) (Idx N k) ℂ :=
  Matrix.kroneckerMap (· * ·) (tensorPow k U) ((tensorPow k U).map (starRingEnd ℂ))
lemma rep_apply (U : QMat N) (i j : Idx N k) :
    rep k U i j = tensorPow k U i.1 j.1 * conj (tensorPow k U i.2 j.2) := rfl
lemma tensorPow_mul (U V : QMat N) : tensorPow k (U * V) = tensorPow k U * tensorPow k V := by
  ext x y
  simp only [tensorPow, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib]
lemma tensorPow_one : tensorPow k (1 : QMat N) = 1 := by
  ext x y
  simp only [tensorPow, Matrix.one_apply]
  rw [Finset.prod_boole]
  simp [funext_iff]
lemma tensorPow_conjTranspose (U : QMat N) : tensorPow k Uᴴ = (tensorPow k U)ᴴ := by
  ext x y
  simp [tensorPow, Matrix.conjTranspose_apply]
lemma tensorPow_smul (z : ℂ) (U : QMat N) : tensorPow k (z • U) = z ^ k • tensorPow k U := by
  ext x y
  simp [tensorPow, Finset.prod_mul_distrib, Finset.prod_const]
lemma rep_mul (U V : QMat N) : rep k (U * V) = rep k U * rep k V := by
  unfold rep
  rw [tensorPow_mul, Matrix.map_mul, ← Matrix.mul_kronecker_mul]
lemma rep_one : rep k (1 : QMat N) = 1 := by
  unfold rep
  rw [tensorPow_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_kronecker_one]
lemma rep_conjTranspose (U : QMat N) : (rep k U)ᴴ = rep k Uᴴ := by
  unfold rep
  rw [Matrix.conjTranspose_kronecker, tensorPow_conjTranspose]
  congr 1
lemma rep_smul (z : ℂ) (hz : ‖z‖ = 1) (U : QMat N) : rep k (z • U) = rep k U := by
  have hz' : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  ext i j
  simp only [rep_apply, tensorPow_smul, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow]
  calc z ^ k * tensorPow k U i.1 j.1 * (conj z ^ k * conj (tensorPow k U i.2 j.2))
      = (z * conj z) ^ k * (tensorPow k U i.1 j.1 * conj (tensorPow k U i.2 j.2)) := by ring
    _ = _ := by rw [hz']; ring
lemma rep_mem_unitary {U : QMat N} (hU : U ∈ Matrix.unitaryGroup (Bits N) ℂ) :
    rep k U ∈ Matrix.unitaryGroup (Idx N k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  rw [Matrix.star_eq_conjTranspose] at hU ⊢
  rw [rep_conjTranspose, ← rep_mul, hU, rep_one]
lemma rep_continuous : Continuous fun U : QMat N => rep k U := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [rep_apply, tensorPow]
  refine Continuous.mul ?_ ?_
  · exact continuous_finsetProd _ fun m _ => continuous_apply_apply _ _
  · exact Complex.continuous_conj.comp (continuous_finsetProd _ fun m _ => continuous_apply_apply _ _)
abbrev eqv (N k : ℕ) := Fintype.equivFin (Idx N k)
def repFin (U : QMat N) : Matrix (Fin (Fintype.card (Idx N k))) (Fin (Fintype.card (Idx N k))) ℂ :=
  (rep k U).submatrix (eqv N k).symm (eqv N k).symm
lemma repFin_mul (U V : QMat N) : repFin k (U * V) = repFin k U * repFin k V := by
  unfold repFin; rw [rep_mul, Matrix.submatrix_mul_equiv]
lemma repFin_one : repFin k (1 : QMat N) = 1 := by
  unfold repFin; rw [rep_one, Matrix.submatrix_one_equiv]
lemma repFin_smul (z : ℂ) (hz : ‖z‖ = 1) (U : QMat N) : repFin k (z • U) = repFin k U := by
  unfold repFin; rw [rep_smul k z hz]
lemma repFin_mem_unitary {U : QMat N} (hU : U ∈ Matrix.unitaryGroup (Bits N) ℂ) :
    repFin k U ∈ Matrix.unitaryGroup (Fin (Fintype.card (Idx N k))) ℂ := by
  have h := rep_mem_unitary k hU
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at h ⊢
  unfold repFin
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, h, Matrix.submatrix_one_equiv]
lemma repFin_continuous : Continuous fun U : QMat N => repFin k U :=
  (rep_continuous k).matrix_submatrix _ _
def mkRep {G : Type} [Group G] [TopologicalSpace G] (f : G →* QMat N)
    (hu : ∀ g, f g ∈ Matrix.unitaryGroup (Bits N) ℂ) (hc : Continuous f) :
    ConstGapCircuits.UnitaryRep G where
  dim := Fintype.card (Idx N k)
  hom :=
    { toFun := fun g => ⟨repFin k (f g), repFin_mem_unitary k (hu g)⟩
      map_one' := Subtype.ext (by simp [repFin_one])
      map_mul' := fun g h => Subtype.ext (by simp [repFin_mul]) }
  continuous_hom := Continuous.subtype_mk ((repFin_continuous k).comp hc) _
lemma mkRep_hom {G : Type} [Group G] [TopologicalSpace G] (f : G →* QMat N)
    (hu : ∀ g, f g ∈ Matrix.unitaryGroup (Bits N) ℂ) (hc : Continuous f) (g : G) :
    ((mkRep k f hu hc).hom g).val = repFin k (f g) := rfl
end Alg
section Norm
open scoped Matrix.Norms.L2Operator
lemma norm_submatrix {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (ι : I ≃ J) (A : Matrix J J ℂ) :
    ‖Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) (A.submatrix ι ι)‖ =
      ‖Matrix.toEuclideanCLM (n := J) (𝕜 := ℂ) A‖ := by
  set L := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ ι
  have h : Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) (A.submatrix ι ι) =
      (L.symm : EuclideanSpace ℂ J →L[ℂ] EuclideanSpace ℂ I).comp
        ((Matrix.toEuclideanCLM (n := J) (𝕜 := ℂ) A).comp
          (L : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ J)) := by
    ext v i
    simp [L, Matrix.mulVec, dotProduct, Equiv.piCongrLeft'_apply]
    exact (Equiv.sum_comp ι.symm _).symm.trans (by simp)
  rw [h, ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
lemma moment_apply {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G] (ν : Measure G) [IsFiniteMeasure ν]
    (ρ : ConstGapCircuits.UnitaryRep G) (i j : Fin ρ.dim) :
    ConstGapCircuits.moment ν ρ i j = ∫ g, (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) i j ∂ν := by
  let Lₗ : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let L : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap Lₗ
  have hc : Continuous fun g => (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) :=
    continuous_subtype_val.comp ρ.continuous_hom
  have hint : Integrable (fun g => (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) ν :=
    hc.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have := L.integral_comp_comm hint
  unfold ConstGapCircuits.moment
  exact this.symm
end Norm
end BPT_F5G
open BrickworkPorterThomas.Convergence MeasureTheory
open scoped ComplexConjugate Matrix
noncomputable section
namespace BPT_F5G
section Lift
open Classical
variable {N : ℕ} (e : Fin 2 ↪ Fin N)
def S : Finset (Fin N) := {e 0, e 1}
lemma mem_range_iff (q : Fin N) : q ∈ Set.range e ↔ q = e 0 ∨ q = e 1 := by
  constructor
  · rintro ⟨j, rfl⟩; fin_cases j <;> simp
  · rintro (h | h) <;> exact ⟨_, h.symm⟩
lemma memS (q : Fin N) : q ∈ S e ↔ q ∈ Set.range e := by
  rw [mem_range_iff]; simp [S]
lemma e01 : e 0 ≠ e 1 := e.injective.ne (by decide)
def upd (x : Bits N) (c : Bits 2) : Bits N :=
  fun i => if i = e 0 then c 0 else if i = e 1 then c 1 else x i
lemma upd_comp (x : Bits N) (c : Bits 2) : upd e x c ∘ e = c := by
  funext j; fin_cases j
  · simp [upd]
  · simp [upd, (e01 e).symm]
lemma upd_off (x : Bits N) (c : Bits 2) (q : Fin N) (hq : q ∉ Set.range e) : upd e x c q = x q := by
  rw [mem_range_iff] at hq; push Not at hq
  simp [upd, hq.1, hq.2]
lemma eq_upd (x w : Bits N) (h : ∀ q, q ∉ Set.range e → x q = w q) : w = upd e x (w ∘ e) := by
  funext i
  by_cases hi : i ∈ Set.range e
  · rcases (mem_range_iff e i).1 hi with rfl | rfl
    · simp [upd]
    · simp [upd, (e01 e).symm]
  · rw [upd_off e x _ i hi, h i hi]
lemma liftGate_apply (A : QMat 2) (x y : Bits N) :
    liftGate e A x y = if (∀ q, q ∉ Set.range e → x q = y q) then A (x ∘ e) (y ∘ e) else 0 := rfl
lemma sum_off (x : Bits N) (f : Bits N → ℂ) (hf : ∀ w, ¬ (∀ q, q ∉ Set.range e → x q = w q) → f w = 0) :
    ∑ w, f w = ∑ c : Bits 2, f (upd e x c) := by
  have hinj : Function.Injective (upd e x) := by
    intro c c' h; rw [← upd_comp e x c, ← upd_comp e x c', h]
  rw [← Finset.sum_image (fun a _ b _ h => hinj h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro w _ hw
  apply hf
  intro hagree
  apply hw
  rw [Finset.mem_image]
  exact ⟨w ∘ e, Finset.mem_univ _, (eq_upd e x w hagree).symm⟩
lemma liftGate_mul (A B : QMat 2) : liftGate e A * liftGate e B = liftGate e (A * B) := by
  ext x y
  rw [Matrix.mul_apply, liftGate_apply e (A * B)]
  split_ifs with hxy
  · rw [sum_off e x]
    · rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      have h1 : ∀ q, q ∉ Set.range e → x q = upd e x c q := fun q hq => (upd_off e x c q hq).symm
      have h2 : ∀ q, q ∉ Set.range e → upd e x c q = y q := fun q hq => by
        rw [upd_off e x c q hq]; exact hxy q hq
      rw [liftGate_apply, liftGate_apply, if_pos h1, if_pos h2, upd_comp]
    · intro w hw; rw [liftGate_apply, if_neg hw, zero_mul]
  · apply Finset.sum_eq_zero
    intro w _
    rw [liftGate_apply, liftGate_apply]
    split_ifs with h1 h2
    · exact absurd (fun q hq => (h1 q hq).trans (h2 q hq)) hxy
    · simp
    · simp
    · simp
lemma liftGate_one : liftGate e (1 : QMat 2) = (1 : QMat N) := by
  ext x y
  rw [liftGate_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    split_ifs with h1 h2
    · exfalso; apply hxy; funext q
      by_cases hq : q ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hq; exact congrFun h2 j
      · exact h1 q hq
    · rfl
    · rfl
lemma liftGate_conjTranspose (A : QMat 2) : (liftGate e A)ᴴ = liftGate e Aᴴ := by
  ext x y
  rw [Matrix.conjTranspose_apply, liftGate_apply, liftGate_apply, Matrix.conjTranspose_apply]
  have hiff : (∀ q, q ∉ Set.range e → y q = x q) ↔ (∀ q, q ∉ Set.range e → x q = y q) :=
    ⟨fun h q hq => (h q hq).symm, fun h q hq => (h q hq).symm⟩
  by_cases h : ∀ q, q ∉ Set.range e → x q = y q
  · rw [if_pos (hiff.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h, star_zero]
lemma liftGate_smul (z : ℂ) (A : QMat 2) : liftGate e (z • A) = z • liftGate e A := by
  ext x y
  rw [Matrix.smul_apply, liftGate_apply, liftGate_apply]
  split_ifs <;> simp
lemma liftGate_inj {A B : QMat 2} (h : liftGate e A = liftGate e B) : A = B := by
  ext a b
  have := congrFun (congrFun h (upd e (fun _ => 0) a)) (upd e (fun _ => 0) b)
  have hc : ∀ q, q ∉ Set.range e → upd e (fun _ => 0) a q = upd e (fun _ => 0) b q := fun q hq => by
    rw [upd_off e _ _ q hq, upd_off e _ _ q hq]
  rwa [liftGate_apply, liftGate_apply, if_pos hc, if_pos hc, upd_comp, upd_comp] at this
lemma liftGate_mem_unitary {A : QMat 2} (hA : A ∈ Matrix.unitaryGroup (Bits 2) ℂ) :
    liftGate e A ∈ Matrix.unitaryGroup (Bits N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hA ⊢
  rw [liftGate_conjTranspose, liftGate_mul, hA, liftGate_one]
def liftHom : SU4 →* QMat N where
  toFun G := liftGate e G.val
  map_one' := liftGate_one e
  map_mul' G H := (liftGate_mul e G.val H.val).symm
lemma liftHom_apply (G : SU4) : liftHom e G = liftGate e G.val := rfl
lemma liftHom_unitary (G : SU4) : liftHom e G ∈ Matrix.unitaryGroup (Bits N) ℂ :=
  liftGate_mem_unitary e (Matrix.mem_specialUnitaryGroup_iff.1 G.prop).1
lemma liftGate_continuous : Continuous fun G : QMat 2 => liftGate e G := by
  refine continuous_pi fun x => continuous_pi fun y => ?_
  simp only [liftGate_apply]
  split_ifs
  · exact continuous_apply_apply _ _
  · exact continuous_const
lemma liftHom_continuous : Continuous (liftHom e) :=
  (liftGate_continuous e).comp continuous_subtype_val
lemma liftGate_commute (G : QMat 2) (A : QMat N)
    (hA : ConstGapCircuits.supportedMatrix (S e)ᶜ A) : liftGate e G * A = A * liftGate e G := by
  obtain ⟨B, hB⟩ := hA
  have hcompl : ∀ i, i ∉ (S e)ᶜ ↔ i ∈ Set.range e := fun i => by
    rw [Finset.mem_compl, not_not, memS]
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  set w0 : Bits N := fun i => if i ∈ Set.range e then y i else x i
  set w1 : Bits N := fun i => if i ∈ Set.range e then x i else y i
  have hw0e : w0 ∘ e = y ∘ e := funext fun j => by
    simp only [w0, Function.comp, if_pos (Set.mem_range_self j)]
  have hw1e : w1 ∘ e = x ∘ e := funext fun j => by
    simp only [w1, Function.comp, if_pos (Set.mem_range_self j)]
  have hw0B : (fun i : ↥(S e)ᶜ => w0 i) = (fun i : ↥(S e)ᶜ => x i) := funext fun i => by
    have : (i : Fin N) ∉ Set.range e := by
      intro h; exact ((hcompl i).2 h) i.2
    simp only [w0, if_neg this]
  have hw1B : (fun i : ↥(S e)ᶜ => w1 i) = (fun i : ↥(S e)ᶜ => y i) := funext fun i => by
    have : (i : Fin N) ∉ Set.range e := by
      intro h; exact ((hcompl i).2 h) i.2
    simp only [w1, if_neg this]
  rw [Finset.sum_eq_single w0, Finset.sum_eq_single w1]
  · have c1 : ∀ q, q ∉ Set.range e → x q = w0 q := fun q hq => by simp only [w0, if_neg hq]
    have c2 : ∀ i, i ∉ (S e)ᶜ → w0 i = y i := fun i hi => by simp only [w0, if_pos ((hcompl i).1 hi)]
    have c3 : ∀ i, i ∉ (S e)ᶜ → x i = w1 i := fun i hi => by simp only [w1, if_pos ((hcompl i).1 hi)]
    have c4 : ∀ q, q ∉ Set.range e → w1 q = y q := fun q hq => by simp only [w1, if_neg hq]
    rw [liftGate_apply, if_pos c1, hB w0 y, if_pos c2, hB x w1, if_pos c3, liftGate_apply,
      if_pos c4, hw0e, hw1e, hw0B, hw1B, mul_comm]
  · intro w _ hw
    rw [hB x w]
    split_ifs with h1
    · rw [liftGate_apply, if_neg, mul_zero]
      intro h2; apply hw; funext i
      by_cases hi : i ∈ Set.range e
      · simp only [w1, if_pos hi]; exact (h1 i ((hcompl i).2 hi)).symm
      · simp only [w1, if_neg hi]; exact h2 i hi
    · rw [zero_mul]
  · simp
  · intro w _ hw
    rw [hB w y]
    split_ifs with h1
    · rw [liftGate_apply, if_neg, zero_mul]
      intro h2; apply hw; funext i
      by_cases hi : i ∈ Set.range e
      · simp only [w0, if_pos hi]; exact h1 i ((hcompl i).2 hi)
      · simp only [w0, if_neg hi]; exact (h2 i hi).symm
    · rw [mul_zero]
  · simp
def mixf (y u : Bits N) : Bits N := fun i => if i ∈ Set.range e then y i else u i
def Auv (u v : Bits N) : QMat N := Matrix.of fun x y =>
  if (∀ i ∈ Set.range e, x i = y i) ∧ (∀ i ∉ Set.range e, x i = u i) ∧ (∀ i ∉ Set.range e, y i = v i)
  then (1 : ℂ) else 0
lemma Auv_supported (u v : Bits N) : ConstGapCircuits.supportedMatrix (S e)ᶜ (Auv e u v) := by
  have hcompl : ∀ i, i ∉ (S e)ᶜ ↔ i ∈ Set.range e := fun i => by
    rw [Finset.mem_compl, not_not, memS]
  have hsub : ∀ i : ↥(S e)ᶜ, (i : Fin N) ∉ Set.range e := fun i h => ((hcompl i).2 h) i.2
  refine ⟨fun α β => if (∀ i : ↥(S e)ᶜ, α i = u i) ∧ (∀ i : ↥(S e)ᶜ, β i = v i) then 1 else 0, ?_⟩
  intro x y
  have k1 : (∀ i, i ∉ (S e)ᶜ → x i = y i) ↔ (∀ i ∈ Set.range e, x i = y i) :=
    ⟨fun h i hi => h i ((hcompl i).2 hi), fun h i hi => h i ((hcompl i).1 hi)⟩
  have k2 : ∀ z w : Bits N, (∀ i : ↥(S e)ᶜ, z i = w i) ↔ (∀ i ∉ Set.range e, z i = w i) :=
    fun z w => ⟨fun h i hi => h ⟨i, by rw [Finset.mem_compl, memS]; exact hi⟩,
      fun h i => h i (hsub i)⟩
  simp only [Auv, Matrix.of_apply, k1, k2]
  split_ifs <;> tauto
lemma Auv_left (u v c y : Bits N) :
    Auv e u v c y = if c = mixf e y u ∧ (∀ i ∉ Set.range e, y i = v i) then 1 else 0 := by
  have : ((∀ i ∈ Set.range e, c i = y i) ∧ (∀ i ∉ Set.range e, c i = u i) ∧
      (∀ i ∉ Set.range e, y i = v i)) ↔ (c = mixf e y u ∧ (∀ i ∉ Set.range e, y i = v i)) := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨funext fun i => ?_, h3⟩
      by_cases hi : i ∈ Set.range e
      · simp [mixf, hi, h1 i hi]
      · simp [mixf, hi, h2 i hi]
    · rintro ⟨rfl, h3⟩
      exact ⟨fun i hi => by simp [mixf, hi], fun i hi => by simp [mixf, hi], h3⟩
  simp only [Auv, Matrix.of_apply, this]
lemma Auv_right (u v x c : Bits N) :
    Auv e u v x c = if c = mixf e x v ∧ (∀ i ∉ Set.range e, x i = u i) then 1 else 0 := by
  have : ((∀ i ∈ Set.range e, x i = c i) ∧ (∀ i ∉ Set.range e, x i = u i) ∧
      (∀ i ∉ Set.range e, c i = v i)) ↔ (c = mixf e x v ∧ (∀ i ∉ Set.range e, x i = u i)) := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨funext fun i => ?_, h2⟩
      by_cases hi : i ∈ Set.range e
      · simp [mixf, hi, h1 i hi]
      · simp [mixf, hi, h3 i hi]
    · rintro ⟨rfl, h2⟩
      exact ⟨fun i hi => by simp [mixf, hi], h2, fun i hi => by simp [mixf, hi]⟩
  simp only [Auv, Matrix.of_apply, this]
lemma sumL (f : Bits N → ℂ) (m : Bits N) (Q : Prop) [Decidable Q] :
    ∑ c, f c * (if c = m ∧ Q then (1 : ℂ) else 0) = if Q then f m else 0 := by
  by_cases hQ : Q <;> simp [hQ]
lemma sumR (f : Bits N → ℂ) (m : Bits N) (Q : Prop) [Decidable Q] :
    ∑ c, (if c = m ∧ Q then (1 : ℂ) else 0) * f c = if Q then f m else 0 := by
  by_cases hQ : Q <;> simp [hQ]
lemma commutant (U : QMat N)
    (hU : ∀ A, ConstGapCircuits.supportedMatrix (S e)ᶜ A → U * A = A * U) :
    U = liftGate e (Matrix.of fun a b => U (upd e (fun _ => 0) a) (upd e (fun _ => 0) b)) := by
  have H : ∀ x y u v : Bits N,
      (if (∀ i ∉ Set.range e, y i = v i) then U x (mixf e y u) else 0) =
      (if (∀ i ∉ Set.range e, x i = u i) then U (mixf e x v) y else 0) := by
    intro x y u v
    have h := congrFun (congrFun (hU (Auv e u v) (Auv_supported e u v)) x) y
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    have hL : ∑ c, U x c * Auv e u v c y =
        if (∀ i ∉ Set.range e, y i = v i) then U x (mixf e y u) else 0 := by
      simp only [Auv_left]; exact sumL _ _ _
    have hR : ∑ c, Auv e u v x c * U c y =
        if (∀ i ∉ Set.range e, x i = u i) then U (mixf e x v) y else 0 := by
      simp only [Auv_right]; exact sumR _ _ _
    rw [← hL, ← hR]; exact h
  have hzero : ∀ x w : Bits N, ¬ (∀ q, q ∉ Set.range e → x q = w q) → U x w = 0 := by
    intro x w hxw
    have h := H x w w w
    have hmw : mixf e w w = w := funext fun i => by simp [mixf]
    rw [if_pos (fun i _ => rfl), if_neg hxw, hmw] at h
    exact h
  have hmix : ∀ x y : Bits N, (∀ q, q ∉ Set.range e → x q = y q) →
      U x y = U (mixf e x (fun _ => 0)) (mixf e y (fun _ => 0)) := by
    intro x y hxy
    have h := H (mixf e x (fun _ => 0)) y (fun _ => 0) y
    have hq : ∀ i ∉ Set.range e, mixf e x (fun _ => 0) i = (fun _ => (0 : Fin 2)) i :=
      fun i hi => by simp [mixf, hi]
    have hmm : mixf e (mixf e x (fun _ => 0)) y = x := funext fun i => by
      by_cases hi : i ∈ Set.range e
      · simp [mixf, hi]
      · simp [mixf, hi, hxy i hi]
    rw [if_pos (fun i _ => rfl), if_pos hq, hmm] at h
    exact h.symm
  have hmu : ∀ x : Bits N, mixf e x (fun _ => 0) = upd e (fun _ => 0) (x ∘ e) := fun x =>
    funext fun i => by
      by_cases h0 : i = e 0
      · subst h0; simp [mixf, upd]
      · by_cases h1 : i = e 1
        · subst h1; simp [mixf, upd, (e01 e).symm]
        · have : i ∉ Set.range e := by rw [mem_range_iff]; tauto
          simp [mixf, upd, h0, h1, this]
  ext x y
  rw [liftGate_apply]
  split_ifs with h
  · rw [Matrix.of_apply, ← hmu, ← hmu, ← hmix x y h]
  · exact hzero x y h
lemma norm_det_unitary {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A ∈ Matrix.unitaryGroup ι ℂ) : ‖A.det‖ = 1 :=
  CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hA)
lemma smul_mem_unitary {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A ∈ Matrix.unitaryGroup ι ℂ) (z : ℂ) (hz : ‖z‖ = 1) : z • A ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA ⊢
  have hz' : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  rw [star_smul, smul_mul_smul_comm, hA, hz', one_smul]
lemma localUnitary_decomp (U : ConstGapCircuits.SU N) (hU : U ∈ ConstGapCircuits.localUnitary (S e)) :
    ∃ G : SU4, ∃ z : ℂ, ‖z‖ = 1 ∧ (U : QMat N) = z • liftGate e G.val := by
  have hU' : ∀ A, ConstGapCircuits.supportedMatrix (S e)ᶜ A → (U : QMat N) * A = A * U := hU
  set B : QMat 2 := Matrix.of fun a b => (U : QMat N) (upd e (fun _ => 0) a) (upd e (fun _ => 0) b)
  have hUB : (U : QMat N) = liftGate e B := commutant e _ hU'
  have hUu : (U : QMat N) ∈ Matrix.unitaryGroup (Bits N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.1 U.prop).1
  have hBu : B ∈ Matrix.unitaryGroup (Bits 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hUu ⊢
    rw [hUB, liftGate_conjTranspose, liftGate_mul, ← liftGate_one e] at hUu
    exact liftGate_inj e hUu
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq B.det (by norm_num : 0 < 4)
  have hdet := norm_det_unitary hBu
  have hz1 : ‖z‖ = 1 := by
    have : ‖z‖ ^ 4 = 1 := by rw [← norm_pow, hz, hdet]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 this
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz1; exact zero_ne_one hz1
  have hzi : ‖z⁻¹‖ = 1 := by rw [norm_inv, hz1, inv_one]
  have hGmem : z⁻¹ • B ∈ Matrix.specialUnitaryGroup (Bits 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨smul_mem_unitary hBu _ hzi, ?_⟩
    rw [Matrix.det_smul]
    have hc : Fintype.card (Bits 2) = 4 := by simp
    rw [hc, ← hz, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hz0)]
  refine ⟨⟨z⁻¹ • B, hGmem⟩, z, hz1, ?_⟩
  rw [hUB, ← liftGate_smul, smul_smul, mul_inv_cancel₀ hz0, one_smul]
lemma lift_to_local (G : SU4) :
    ∃ U : ConstGapCircuits.SU N, U ∈ ConstGapCircuits.localUnitary (S e) ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ (U : QMat N) = z • liftGate e G.val := by
  have hV := liftHom_unitary e G
  rw [liftHom_apply] at hV
  set V := liftGate e G.val
  have hd := norm_det_unitary hV
  have hcard : 0 < Fintype.card (Bits N) := Fintype.card_pos
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (V.det)⁻¹ hcard
  have hd0 : V.det ≠ 0 := by intro h; rw [h, norm_zero] at hd; exact zero_ne_one hd
  have hw1 : ‖w‖ = 1 := by
    have : ‖w‖ ^ Fintype.card (Bits N) = 1 := by rw [← norm_pow, hw, norm_inv, hd, inv_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hcard.ne').1 this
  have hmem : w • V ∈ Matrix.specialUnitaryGroup (Bits N) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨smul_mem_unitary hV _ hw1, ?_⟩
    rw [Matrix.det_smul, hw, inv_mul_cancel₀ hd0]
  refine ⟨⟨w • V, hmem⟩, ?_, w, hw1, rfl⟩
  show ∀ A, ConstGapCircuits.supportedMatrix (S e)ᶜ A → (w • V) * A = A * (w • V)
  intro A hA
  rw [smul_mul_assoc, mul_smul_comm, liftGate_commute e _ A hA]
end Lift
end BPT_F5G
open BrickworkPorterThomas.Convergence MeasureTheory
open scoped ComplexConjugate Matrix
noncomputable section
namespace BPT_F5G
instance scMat (ι : Type) [Fintype ι] : SecondCountableTopology (Matrix ι ι ℂ) :=
  inferInstanceAs (SecondCountableTopology (ι → ι → ℂ))
instance scSU (ι : Type) [Fintype ι] [DecidableEq ι] : SecondCountableTopology (SU ι) :=
  TopologicalSpace.Subtype.secondCountableTopology _
instance haarSU_prob (ι : Type) [Fintype ι] [DecidableEq ι] : IsProbabilityMeasure (haarSU ι) :=
  ⟨Measure.haarMeasure_self⟩
section Integ
variable {N : ℕ} (k : ℕ)
def intRep {α : Type} [MeasurableSpace α] (μ : Measure α) (f : α → QMat N) :
    Matrix (Idx N k) (Idx N k) ℂ :=
  Matrix.of fun i j => ∫ a, rep k (f a) i j ∂μ
lemma rep_entry_le {U : QMat N} (hU : U ∈ Matrix.unitaryGroup (Bits N) ℂ) (i j : Idx N k) :
    ‖rep k U i j‖ ≤ 1 := by
  have h1 : ∀ x a : Fin k → Bits N, ‖tensorPow k U x a‖ ≤ 1 := by
    intro x a
    simp only [tensorPow]
    rw [norm_prod]
    exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun m _ => entry_norm_bound_of_unitary hU _ _
  rw [rep_apply, norm_mul, Complex.norm_conj]
  exact mul_le_one₀ (h1 _ _) (norm_nonneg _) (h1 _ _)
lemma rep_entry_continuous (i j : Idx N k) : Continuous fun U : QMat N => rep k U i j :=
  (continuous_apply_apply i j).comp (rep_continuous k)
lemma integrable_rep {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → QMat N) (hf : Measurable f) (hu : ∀ a, f a ∈ Matrix.unitaryGroup (Bits N) ℂ)
    (i j : Idx N k) : Integrable (fun a => rep k (f a) i j) μ :=
  Integrable.of_bound ((rep_entry_continuous k i j).measurable.comp hf).aestronglyMeasurable 1
    (ae_of_all _ fun a => rep_entry_le k (hu a) i j)
lemma intRep_prod {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α → QMat N) (g : β → QMat N) (hf : Measurable f) (hg : Measurable g)
    (hfu : ∀ a, f a ∈ Matrix.unitaryGroup (Bits N) ℂ) (hgu : ∀ b, g b ∈ Matrix.unitaryGroup (Bits N) ℂ) :
    intRep k (μ.prod ν) (fun p => f p.1 * g p.2) = intRep k μ f * intRep k ν g := by
  ext i j
  simp only [intRep, Matrix.of_apply, rep_mul, Matrix.mul_apply]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun c _ => ?_
    exact integral_prod_mul (fun a => rep k (f a) i c) (fun b => rep k (g b) c j)
  · intro c _
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun p => ?_)
    · exact (((rep_entry_continuous k i c).measurable.comp (hf.comp measurable_fst)).mul
        ((rep_entry_continuous k c j).measurable.comp (hg.comp measurable_snd))).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_one₀ (rep_entry_le k (hfu _) _ _) (norm_nonneg _) (rep_entry_le k (hgu _) _ _)
lemma intRep_one {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] :
    intRep k μ (fun _ => (1 : QMat N)) = 1 := by
  ext i j
  simp [intRep, rep_one]
lemma unitary_list_prod (l : List (QMat N)) (h : ∀ A ∈ l, A ∈ Matrix.unitaryGroup (Bits N) ℂ) :
    l.prod ∈ Matrix.unitaryGroup (Bits N) ℂ :=
  Submonoid.list_prod_mem _ h
lemma intRep_listprod (m : ℕ) (F : Fin m → SU4 → QMat N) (hF : ∀ p, Continuous (F p))
    (hU : ∀ p G, F p G ∈ Matrix.unitaryGroup (Bits N) ℂ) :
    intRep k (Measure.pi fun _ : Fin m => haarSU (Bits 2))
        (fun h => ((List.finRange m).map fun p => F p (h p)).prod) =
      ((List.finRange m).map fun p => intRep k (haarSU (Bits 2)) (F p)).prod := by
  induction m with
  | zero => simp [intRep_one]
  | succ m ih =>
    have e := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => haarSU (Bits 2)) 0
    have hφ : ∀ i j, ∫ h, rep k (((List.finRange (m + 1)).map fun p => F p (h p)).prod) i j
        ∂(Measure.pi fun _ : Fin (m + 1) => haarSU (Bits 2)) =
        ∫ y, rep k (F 0 y.1 * ((List.finRange m).map fun p => F p.succ (y.2 p)).prod) i j
          ∂((haarSU (Bits 2)).prod (Measure.pi fun _ : Fin m => haarSU (Bits 2))) := by
      intro i j
      rw [← e.integral_comp'
        (fun y => rep k (F 0 y.1 * ((List.finRange m).map fun p => F p.succ (y.2 p)).prod) i j)]
      congr 1
      funext h
      simp [List.finRange_succ, MeasurableEquiv.piFinSuccAbove_apply, Fin.tail]; rfl
    have hcont : Continuous fun t : Fin m → SU4 => ((List.finRange m).map fun p => F p.succ (t p)).prod :=
      continuous_list_prod _ fun p _ => (hF p.succ).comp (continuous_apply p)
    have hprod := intRep_prod k (haarSU (Bits 2)) (Measure.pi fun _ : Fin m => haarSU (Bits 2)) (F 0)
      (fun t => ((List.finRange m).map fun p => F p.succ (t p)).prod) (hF 0).measurable
      hcont.measurable (hU 0) (fun t => unitary_list_prod _ (by
        intro A hA; simp only [List.mem_map] at hA; obtain ⟨p, _, rfl⟩ := hA; exact hU _ _))
    have ih' := ih (fun p => F p.succ) (fun p => hF p.succ) (fun p => hU p.succ)
    calc intRep k (Measure.pi fun _ : Fin (m + 1) => haarSU (Bits 2))
          (fun h => ((List.finRange (m + 1)).map fun p => F p (h p)).prod)
        = intRep k ((haarSU (Bits 2)).prod (Measure.pi fun _ : Fin m => haarSU (Bits 2)))
          (fun y => F 0 y.1 * ((List.finRange m).map fun p => F p.succ (y.2 p)).prod) := by
          ext i j; exact hφ i j
      _ = _ := by
          rw [hprod, ih', List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
          rfl
lemma circuitMat_succ (M l : ℕ) (g : Gates M (l + 1)) :
    circuitMat M (l + 1) g = layerMat M l (g (Fin.last l)) * circuitMat M l (fun j => g j.castSucc) := by
  unfold circuitMat
  rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
  simp
lemma foldl_continuous {X : Type} [TopologicalSpace X] (l : List ℕ) (F : ℕ → X → QMat N)
    (hF : ∀ j, Continuous (F j)) (U0 : X → QMat N) (h0 : Continuous U0) :
    Continuous fun x => l.foldl (fun U j => F j x * U) (U0 x) := by
  induction l generalizing U0 with
  | nil => simpa using h0
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact ih (fun x => F a x * U0 x) ((hF a).mul h0)
lemma layerMat_continuous (M j : ℕ) : Continuous (layerMat M j) := by
  unfold layerMat
  exact continuous_list_prod _ fun p _ =>
    (liftGate_continuous _).comp (continuous_subtype_val.comp (continuous_apply p))
lemma circuitMat_continuous (M l : ℕ) : Continuous (circuitMat M l) := by
  unfold circuitMat
  have := foldl_continuous ((List.finRange l).map Fin.val)
    (fun j (g : Gates M l) => if h : j < l then layerMat M j (g ⟨j, h⟩) else 1)
    (fun j => by
      by_cases h : j < l
      · simp only [h, dite_true]; exact (layerMat_continuous M j).comp (continuous_apply _)
      · simp only [h, dite_false]; exact continuous_const)
    (fun _ => 1) continuous_const
  convert this using 2 with g
  rw [List.foldl_map]
  congr 1
  funext U j
  simp [j.isLt]
lemma layerMat_unitary (M j : ℕ) (g : Fin M → SU4) :
    layerMat M j g ∈ Matrix.unitaryGroup (Bits (2 * M)) ℂ := by
  unfold layerMat
  refine unitary_list_prod _ fun A hA => ?_
  simp only [List.mem_map] at hA
  obtain ⟨p, _, rfl⟩ := hA
  exact liftGate_mem_unitary _ (Matrix.mem_specialUnitaryGroup_iff.1 (g p).prop).1
end Integ
end BPT_F5G
open BrickworkPorterThomas.Convergence MeasureTheory
open scoped ComplexConjugate Matrix
noncomputable section
namespace BPT_F5G
section Circ
variable (k : ℕ)
abbrev layerLaw (M : ℕ) : Measure (Fin M → SU4) := Measure.pi fun _ : Fin M => haarSU (Bits 2)
instance gateLaw_prob (M l : ℕ) : IsProbabilityMeasure (gateLaw M l) := by
  unfold gateLaw; infer_instance
lemma circuitMat_unitary (M l : ℕ) (g : Gates M l) :
    circuitMat M l g ∈ Matrix.unitaryGroup (Bits (2 * M)) ℂ := by
  induction l with
  | zero => simp [circuitMat]
  | succ l ih =>
    rw [circuitMat_succ]
    exact mul_mem (layerMat_unitary M l _) (ih _)
lemma intRep_circuit_succ (M l : ℕ) :
    intRep k (gateLaw M (l + 1)) (circuitMat M (l + 1)) =
      intRep k (layerLaw M) (layerMat M l) * intRep k (gateLaw M l) (circuitMat M l) := by
  have e := measurePreserving_piFinSuccAbove (fun _ : Fin (l + 1) => layerLaw M) (Fin.last l)
  have hprod := intRep_prod k (layerLaw M) (gateLaw M l) (layerMat M l) (circuitMat M l)
    (layerMat_continuous M l).measurable (circuitMat_continuous M l).measurable
    (layerMat_unitary M l) (circuitMat_unitary M l)
  rw [← hprod]
  ext i j
  simp only [intRep, Matrix.of_apply]
  rw [show gateLaw M (l + 1) = Measure.pi (fun _ => layerLaw M) from rfl,
    show gateLaw M l = Measure.pi (fun _ => layerLaw M) from rfl]
  rw [← e.integral_comp' (fun y => rep k (layerMat M l y.1 * circuitMat M l y.2) i j)]
  congr 1
  funext g
  rw [circuitMat_succ]
  simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.succAbove_last]
  rfl
lemma intRep_layer (M j : ℕ) :
    intRep k (layerLaw M) (layerMat M j) =
      ((List.finRange M).map fun p =>
        intRep k (haarSU (Bits 2)) (fun G => liftGate (ShallowShadows.ShadowNorm.brickPair M j p) G.val)).prod :=
  intRep_listprod k M (fun p G => liftGate (ShallowShadows.ShadowNorm.brickPair M j p) G.val)
    (fun p => (liftGate_continuous _).comp continuous_subtype_val)
    (fun p G => liftGate_mem_unitary _ (Matrix.mem_specialUnitaryGroup_iff.1 G.prop).1)
lemma twirlCoeff_circuit (M l : ℕ) (x y a b : Fin k → Bits (2 * M)) :
    twirlCoeff (circuitLaw M l) k x y a b = intRep k (gateLaw M l) (circuitMat M l) (x, y) (a, b) := by
  unfold twirlCoeff circuitLaw intRep
  show ∫ U, rep k U (x, y) (a, b) ∂(Measure.map (circuitMat M l) (gateLaw M l)) = _
  rw [integral_map (circuitMat_continuous M l).measurable.aemeasurable
    (rep_entry_continuous k (x, y) (a, b)).aestronglyMeasurable]
  rfl
lemma twirlCoeff_haar (N : ℕ) (x y a b : Fin k → Bits N) :
    twirlCoeff (haarLaw N) k x y a b = intRep k (haarSU (Bits N)) (fun U => U.val) (x, y) (a, b) := by
  unfold twirlCoeff haarLaw intRep
  show ∫ U, rep k U (x, y) (a, b) ∂(Measure.map Subtype.val (haarSU (Bits N))) = _
  rw [integral_map continuous_subtype_val.measurable.aemeasurable
    (rep_entry_continuous k (x, y) (a, b)).aestronglyMeasurable]
  rfl
end Circ
section Proj
variable {N : ℕ} (k : ℕ)
def suHom (N : ℕ) : ConstGapCircuits.SU N →* QMat N := (Matrix.specialUnitaryGroup (Bits N) ℂ).subtype
def ρN (N k : ℕ) : ConstGapCircuits.UnitaryRep (ConstGapCircuits.SU N) :=
  mkRep k (suHom N) (fun U => (Matrix.mem_specialUnitaryGroup_iff.1 U.prop).1) continuous_subtype_val
def σe (e : Fin 2 ↪ Fin N) : ConstGapCircuits.UnitaryRep SU4 :=
  mkRep k (liftHom e) (liftHom_unitary e) (liftHom_continuous e)
lemma ρN_hom (U : ConstGapCircuits.SU N) : ((ρN N k).hom U).val = repFin k U.val := rfl
lemma σe_hom (e : Fin 2 ↪ Fin N) (G : SU4) : ((σe k e).hom G).val = repFin k (liftGate e G.val) := rfl
def Qp (S : Finset (Fin N)) : Matrix (Fin (Fintype.card (Idx N k))) (Fin (Fintype.card (Idx N k))) ℂ :=
  ConstGapCircuits.subgroupProjector (ConstGapCircuits.localUnitary S) (ρN N k)
def Pp (N k : ℕ) : Matrix (Fin (Fintype.card (Idx N k))) (Fin (Fintype.card (Idx N k))) ℂ :=
  ConstGapCircuits.invariantProjector (ρN N k)
lemma submatrix_apply_eqv (A : Matrix (Fin (Fintype.card (Idx N k))) (Fin (Fintype.card (Idx N k))) ℂ)
    (i j : Idx N k) : A.submatrix (eqv N k) (eqv N k) i j = A (eqv N k i) (eqv N k j) := rfl
lemma moment_mkRep {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G] (f : G →* QMat N)
    (hu : ∀ g, f g ∈ Matrix.unitaryGroup (Bits N) ℂ) (hc : Continuous f)
    (ν : Measure G) [IsFiniteMeasure ν] (i j : Idx N k) :
    ConstGapCircuits.moment ν (mkRep k f hu hc) (eqv N k i) (eqv N k j) = ∫ g, rep k (f g) i j ∂ν := by
  have h := moment_apply ν (mkRep k f hu hc) (eqv N k i) (eqv N k j)
  rw [h]
  congr 1
  funext g
  show repFin k (f g) (eqv N k i) (eqv N k j) = _
  simp [repFin]
lemma haar_intRep_eq :
    intRep k (haarSU (Bits N)) (fun U => U.val) = (Pp N k).submatrix (eqv N k) (eqv N k) := by
  ext i j
  show intRep k (haarSU (Bits N)) (fun U => U.val) i j =
    ConstGapCircuits.moment (ConstGapCircuits.haarProbability (G := ConstGapCircuits.SU N))
      (ρN N k) (eqv N k i) (eqv N k j)
  unfold ρN
  exact Eq.trans rfl (moment_mkRep k (suHom N) _ _ _ i j).symm
lemma gate_intRep_eq_inv (e : Fin 2 ↪ Fin N) :
    intRep k (haarSU (Bits 2)) (fun G => liftGate e G.val) =
      (ConstGapCircuits.invariantProjector (σe k e)).submatrix (eqv N k) (eqv N k) := by
  ext i j
  show intRep k (haarSU (Bits 2)) (fun G => liftGate e G.val) i j =
    ConstGapCircuits.moment (ConstGapCircuits.haarProbability (G := SU4))
      (σe k e) (eqv N k i) (eqv N k j)
  unfold σe
  exact Eq.trans rfl (moment_mkRep k (liftHom e) _ _ _ i j).symm
lemma inv_eq_Qp (e : Fin 2 ↪ Fin N) :
    ConstGapCircuits.invariantProjector (σe k e) = Qp k (S e) := by
  have hQ := ConstGapCircuits.CG.subgroupProjector_spec (ConstGapCircuits.localUnitary (S e)) (ρN N k)
  have hP := ConstGapCircuits.CG.invariantProjector_spec (σe k e)
  set E : Matrix (Fin (Fintype.card (Idx N k))) (Fin (Fintype.card (Idx N k))) ℂ :=
    ConstGapCircuits.invariantProjector (σe k e)
  set F : Matrix (Fin (Fintype.card (Idx N k))) (Fin (Fintype.card (Idx N k))) ℂ := Qp k (S e)
  have hFE : ∀ v, F.mulVec v = v → E.mulVec v = v := by
    intro v hv
    refine (hP.2.2.2 v).2 fun G => ?_
    obtain ⟨U, hU, z, hz, hUeq⟩ := lift_to_local e G
    have h := (hQ.2.2.2 v).1 hv U hU
    have : ((σe k e).hom G).val = ((ρN N k).hom U).val := by
      show repFin k (liftGate e G.val) = repFin k U.val
      rw [hUeq, repFin_smul k z hz]
    rw [this]; exact h
  have hEF : ∀ v, E.mulVec v = v → F.mulVec v = v := by
    intro v hv
    refine (hQ.2.2.2 v).2 fun U hU => ?_
    obtain ⟨G, z, hz, hUeq⟩ := localUnitary_decomp e U hU
    have h := (hP.2.2.2 v).1 hv G
    have : ((ρN N k).hom U).val = ((σe k e).hom G).val := by
      show repFin k U.val = repFin k (liftGate e G.val)
      rw [hUeq, repFin_smul k z hz]
    rw [this]; exact h
  have h1 := ConstGapCircuits.CG.projector_le_of_fixed E F ⟨hP.1, hP.2.1⟩ ⟨hQ.1, hQ.2.1⟩ hFE
  have h2 := ConstGapCircuits.CG.projector_le_of_fixed F E ⟨hQ.1, hQ.2.1⟩ ⟨hP.1, hP.2.1⟩ hEF
  calc E = E * F := h2.2.1.symm
    _ = F := h1.1
lemma gate_intRep_eq (e : Fin 2 ↪ Fin N) :
    intRep k (haarSU (Bits 2)) (fun G => liftGate e G.val) = (Qp k (S e)).submatrix (eqv N k) (eqv N k) := by
  rw [gate_intRep_eq_inv, inv_eq_Qp]
  rfl
end Proj
end BPT_F5G
open BrickworkPorterThomas.Convergence MeasureTheory
open scoped ComplexConjugate Matrix
noncomputable section
namespace BPT_F5G
section Gen
open scoped Matrix.Norms.L2Operator
variable {d : ℕ}
lemma norm_le_one_of_proj (A : Matrix (Fin d) (Fin d) ℂ) (h1 : A * A = A) (h2 : A.IsHermitian) :
    ‖A‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [h2.eq, h1] at h
  nlinarith [norm_nonneg A]
lemma list_prod_mul_P (P : Matrix (Fin d) (Fin d) ℂ) (l : List (Matrix (Fin d) (Fin d) ℂ))
    (h : ∀ A ∈ l, A * P = P) : l.prod * P = P := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons, mul_assoc, ih (fun A hA => h A (List.mem_cons_of_mem _ hA)),
      h a List.mem_cons_self]
lemma P_mul_list_prod (P : Matrix (Fin d) (Fin d) ℂ) (l : List (Matrix (Fin d) (Fin d) ℂ))
    (h : ∀ A ∈ l, P * A = P) : P * l.prod = P := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons, ← mul_assoc, h a List.mem_cons_self,
      ih (fun A hA => h A (List.mem_cons_of_mem _ hA))]
lemma list_prod_norm (l : List (Matrix (Fin d) (Fin d) ℂ)) (h : ∀ A ∈ l, ‖A‖ ≤ 1) :
    ‖l.prod‖ ≤ 1 := by
  induction l with
  | nil => exact norm_le_one_of_proj 1 (mul_one 1) Matrix.isHermitian_one
  | cons a t ih =>
    rw [List.prod_cons]
    calc ‖a * t.prod‖ ≤ ‖a‖ * ‖t.prod‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * 1 := mul_le_mul (h a List.mem_cons_self)
          (ih fun A hA => h A (List.mem_cons_of_mem _ hA)) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
lemma list_prod_hermitian (l : List (Matrix (Fin d) (Fin d) ℂ)) (hH : ∀ A ∈ l, A.IsHermitian)
    (hc : l.Pairwise Commute) : l.prod.IsHermitian := by
  induction l with
  | nil => simpa using Matrix.isHermitian_one
  | cons a t ih =>
    rw [List.pairwise_cons] at hc
    have iht := ih (fun A hA => hH A (List.mem_cons_of_mem _ hA)) hc.2
    rw [List.prod_cons]
    show (a * t.prod)ᴴ = a * t.prod
    rw [Matrix.conjTranspose_mul, iht.eq, (hH a List.mem_cons_self).eq]
    exact ((Commute.list_prod_right t a hc.1).eq).symm
end Gen
section Pairs
def pairS (M j : ℕ) (p : Fin M) : Finset (Fin (2 * M)) := S (ShallowShadows.ShadowNorm.brickPair M j p)
lemma bp_val0 (M j : ℕ) (p : Fin M) :
    (ShallowShadows.ShadowNorm.brickPair M j p 0).val = if j % 2 = 0 then 2 * p.val else 2 * p.val + 1 := by
  unfold ShallowShadows.ShadowNorm.brickPair
  split_ifs <;> rfl
lemma mod_helper (M : ℕ) (p : Fin M) :
    (2 * p.val + 2) % (2 * M) = if p.val + 1 < M then 2 * p.val + 2 else 0 := by
  have := p.isLt
  split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · have h2 : 2 * p.val + 2 = 2 * M := by omega
    rw [h2, Nat.mod_self]
lemma bp_val1 (M j : ℕ) (p : Fin M) :
    (ShallowShadows.ShadowNorm.brickPair M j p 1).val =
      if j % 2 = 0 then 2 * p.val + 1 else (if p.val + 1 < M then 2 * p.val + 2 else 0) := by
  rw [← mod_helper]
  unfold ShallowShadows.ShadowNorm.brickPair
  split_ifs <;> rfl
lemma brickPair_mod (M j : ℕ) : ShallowShadows.ShadowNorm.brickPair M j = ShallowShadows.ShadowNorm.brickPair M (j % 2) := by
  funext p
  unfold ShallowShadows.ShadowNorm.brickPair
  simp [Nat.mod_mod]
lemma pairS_disjoint (M j : ℕ) (p q : Fin M) (hpq : p ≠ q) : Disjoint (pairS M j p) (pairS M j q) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  simp only [pairS, S, Finset.mem_insert, Finset.mem_singleton] at ha hb
  have hv : p.val ≠ q.val := fun h => hpq (Fin.ext h)
  have := p.isLt; have := q.isLt
  rcases ha with rfl | rfl <;> rcases hb with h | h <;>
  · have h' := congrArg Fin.val h
    simp only [bp_val0, bp_val1] at h'
    split_ifs at h' <;> omega
end Pairs
section Lay
open scoped Matrix.Norms.L2Operator
variable (k : ℕ)
def Lay (M j : ℕ) := ((List.finRange M).map fun p => Qp k (pairS M j p)).prod
def Cp (M : ℕ) : ℕ → Matrix (Fin (Fintype.card (Idx (2 * M) k))) (Fin (Fintype.card (Idx (2 * M) k))) ℂ
  | 0 => 1
  | l + 1 => Lay k M l * Cp M l
lemma Qp_spec {N : ℕ} (S : Finset (Fin N)) : Qp k S * Qp k S = Qp k S ∧ (Qp k S).IsHermitian :=
  let h := ConstGapCircuits.CG.subgroupProjector_spec (ConstGapCircuits.localUnitary S) (ρN N k)
  ⟨h.1, h.2.1⟩
lemma Pp_spec (N : ℕ) : Pp N k * Pp N k = Pp N k ∧ (Pp N k).IsHermitian :=
  let h := ConstGapCircuits.CG.invariantProjector_spec (ρN N k)
  ⟨h.1, h.2.1⟩
lemma Qp_P {N : ℕ} (S : Finset (Fin N)) : Qp k S * Pp N k = Pp N k ∧ Pp N k * Qp k S = Pp N k := by
  have hQ := ConstGapCircuits.CG.subgroupProjector_spec (ConstGapCircuits.localUnitary S) (ρN N k)
  have hP := ConstGapCircuits.CG.invariantProjector_spec (ρN N k)
  have := ConstGapCircuits.CG.projector_le_of_fixed (Qp k S) (Pp N k) ⟨hQ.1, hQ.2.1⟩ ⟨hP.1, hP.2.1⟩
    (fun v hv => (hQ.2.2.2 v).2 fun U _ => (hP.2.2.2 v).1 hv U)
  exact ⟨this.1, this.2.1⟩
lemma Qp_norm {N : ℕ} (S : Finset (Fin N)) : ‖Qp k S‖ ≤ 1 :=
  norm_le_one_of_proj _ (Qp_spec k S).1 (Qp_spec k S).2
lemma Qp_commute {N : ℕ} (S T : Finset (Fin N)) (h : Disjoint S T) : Commute (Qp k S) (Qp k T) :=
  ConstGapCircuits.CG.subgroupProjector_commute _ _ (ConstGapCircuits.CG.localUnitary_commute S T h) _
lemma Lay_P (M j : ℕ) : Lay k M j * Pp (2 * M) k = Pp (2 * M) k ∧ Pp (2 * M) k * Lay k M j = Pp (2 * M) k := by
  constructor
  · apply list_prod_mul_P
    intro A hA; simp only [List.mem_map] at hA; obtain ⟨p, _, rfl⟩ := hA; exact (Qp_P k _).1
  · apply P_mul_list_prod
    intro A hA; simp only [List.mem_map] at hA; obtain ⟨p, _, rfl⟩ := hA; exact (Qp_P k _).2
lemma Lay_norm (M j : ℕ) : ‖Lay k M j‖ ≤ 1 := by
  apply list_prod_norm
  intro A hA; simp only [List.mem_map] at hA; obtain ⟨p, _, rfl⟩ := hA; exact Qp_norm k _
lemma Lay_mod (M j : ℕ) : Lay k M j = Lay k M (j % 2) := by
  unfold Lay pairS; rw [brickPair_mod M j]
lemma Lay_hermitian (M j : ℕ) : (Lay k M j).IsHermitian := by
  apply list_prod_hermitian
  · intro A hA; simp only [List.mem_map] at hA; obtain ⟨p, _, rfl⟩ := hA; exact (Qp_spec k _).2
  · rw [List.pairwise_map]
    exact (List.nodup_finRange M).imp fun {p q} hpq => Qp_commute k _ _ (pairS_disjoint M j p q hpq)
end Lay
end BPT_F5G
open BrickworkPorterThomas.Convergence MeasureTheory
open scoped ComplexConjugate Matrix
noncomputable section
namespace BPT_F5G
section Lists
lemma map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp
lemma range_evens (m : ℕ) :
    (List.range (2 * m + 1)).filter (fun a => a % 2 = 0) = (List.range (m + 1)).map (fun p => 2 * p) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 : (2 * m + 1) % 2 = 1 := by omega
    have h2 : (2 * m + 1 + 1) % 2 = 0 := by omega
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by ring, @List.range_succ (2 * m + 1 + 1),
      @List.range_succ (2 * m + 1), List.filter_append, List.filter_append, ih,
      @List.range_succ (m + 1), List.map_append]
    simp [h1, h2]
    try ring
lemma range_odds (m : ℕ) :
    (List.range (2 * m + 1)).filter (fun a => a % 2 = 1) = (List.range m).map (fun p => 2 * p + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 : (2 * m + 1) % 2 = 1 := by omega
    have h2 : (2 * m + 1 + 1) % 2 = 0 := by omega
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by ring, @List.range_succ (2 * m + 1 + 1),
      @List.range_succ (2 * m + 1), List.filter_append, List.filter_append, ih,
      @List.range_succ m, List.map_append]
    simp [h1, h2]
def fe (n a : ℕ) : Finset (Fin n) :=
  if h : a + 1 < n then {⟨a, by omega⟩, ⟨a + 1, h⟩} else ∅
lemma edgeSupport_eq (n : ℕ) (j : Fin (n - 1)) : ConstGapCircuits.edgeSupport n j = fe n j.val := by
  have := j.isLt
  unfold ConstGapCircuits.edgeSupport fe
  rw [dif_pos (by omega)]
lemma pairS0_eq (M : ℕ) (p : Fin M) : pairS M 0 p = fe (2 * M) (2 * p.val) := by
  have := p.isLt
  unfold fe
  rw [dif_pos (by omega)]
  ext a
  simp only [pairS, S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, bp_val0, bp_val1]
  simp
lemma pairS1_eq (M' : ℕ) (p : Fin M') :
    pairS (M' + 1) 1 p.castSucc = fe (2 * (M' + 1)) (2 * p.val + 1) := by
  have := p.isLt
  unfold fe
  rw [dif_pos (by omega)]
  ext a
  simp only [pairS, S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, bp_val0, bp_val1,
    Fin.val_castSucc]
  simp [show p.val + 1 < M' + 1 by omega]
lemma evens_map (M' : ℕ) :
    ((List.finRange (2 * (M' + 1) - 1)).filter (fun j => j.val % 2 = 0)).map
        (ConstGapCircuits.edgeSupport (2 * (M' + 1))) =
      (List.finRange (M' + 1)).map (pairS (M' + 1) 0) := by
  have hL : ((List.finRange (2 * (M' + 1) - 1)).filter (fun j => j.val % 2 = 0)).map
        (ConstGapCircuits.edgeSupport (2 * (M' + 1))) =
      (((List.finRange (2 * (M' + 1) - 1)).map Fin.val).filter (fun a => a % 2 = 0)).map
        (fe (2 * (M' + 1))) := by
    rw [List.filter_map, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    simp [edgeSupport_eq]
  rw [hL, map_val_finRange, show 2 * (M' + 1) - 1 = 2 * M' + 1 by omega, range_evens, List.map_map]
  rw [← map_val_finRange, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  simp [pairS0_eq]
lemma odds_map (M' : ℕ) :
    ((List.finRange (2 * (M' + 1) - 1)).filter (fun j => j.val % 2 = 1)).map
        (ConstGapCircuits.edgeSupport (2 * (M' + 1))) =
      (List.finRange M').map (fun p => pairS (M' + 1) 1 p.castSucc) := by
  have hL : ((List.finRange (2 * (M' + 1) - 1)).filter (fun j => j.val % 2 = 1)).map
        (ConstGapCircuits.edgeSupport (2 * (M' + 1))) =
      (((List.finRange (2 * (M' + 1) - 1)).map Fin.val).filter (fun a => a % 2 = 1)).map
        (fe (2 * (M' + 1))) := by
    rw [List.filter_map, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    simp [edgeSupport_eq]
  rw [hL, map_val_finRange, show 2 * (M' + 1) - 1 = 2 * M' + 1 by omega, range_odds, List.map_map]
  rw [← map_val_finRange, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  simp [pairS1_eq]
end Lists
section Gap
open scoped Matrix.Norms.L2Operator
variable (k : ℕ)
def Ol (M' : ℕ) := ((List.finRange M').map fun p => Qp k (pairS (M' + 1) 1 p.castSucc)).prod
instance mm2 (n : ℕ) : MeasurableMul₂ (ConstGapCircuits.SU n) := inferInstance
lemma moment_bruc (M' : ℕ) :
    ConstGapCircuits.moment (ConstGapCircuits.bruc (2 * (M' + 1))) (ρN (2 * (M' + 1)) k) =
      Lay k (M' + 1) 0 * Ol k M' := by
  unfold ConstGapCircuits.bruc ConstGapCircuits.brickwork
  rw [ConstGapCircuits.CG.moment_measureProduct]
  · rw [List.map_append, List.prod_append, List.map_map, List.map_map]
    unfold Lay Ol
    congr 1
    · have := congrArg (List.map (fun S => Qp k S)) (evens_map M')
      rw [List.map_map, List.map_map] at this
      exact congrArg List.prod this
    · have := congrArg (List.map (fun S => Qp k S)) (odds_map M')
      rw [List.map_map, List.map_map] at this
      exact congrArg List.prod this
  · intro μ hμ
    simp only [List.mem_append, List.mem_map] at hμ
    rcases hμ with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ <;> infer_instance
lemma gap_bound (M' : ℕ) :
    ‖Lay k (M' + 1) 0 * Ol k M' - Pp (2 * (M' + 1)) k‖ ≤ 1 - 1 / (2 : ℝ) ^ 53 := by
  have hgap := ConstGapCircuits.brickwork_unitary_gap (2 * (M' + 1)) (by omega)
  unfold ConstGapCircuits.spectralGap at hgap
  have hbdd : BddBelow (Set.range fun ρ : ConstGapCircuits.UnitaryRep (ConstGapCircuits.SU (2 * (M' + 1))) =>
      ConstGapCircuits.repGap (ConstGapCircuits.bruc (2 * (M' + 1))) ρ) := by
    by_contra h
    rw [Real.iInf_of_not_bddBelow h] at hgap
    norm_num at hgap
  have hle := ciInf_le hbdd (ρN (2 * (M' + 1)) k)
  have h2 := lt_of_lt_of_le hgap hle
  unfold ConstGapCircuits.repGap ConstGapCircuits.essentialNorm ConstGapCircuits.opNorm at h2
  rw [moment_bruc] at h2
  exact le_of_lt (lt_sub_comm.mp h2)
end Gap
end BPT_F5G
open BrickworkPorterThomas.Convergence MeasureTheory
open scoped ComplexConjugate Matrix
noncomputable section
namespace BPT_F5G
section Iter
open scoped Matrix.Norms.L2Operator
variable (k : ℕ)
lemma P_mul_pow {d : ℕ} (X P : Matrix (Fin d) (Fin d) ℂ) (hPX : P * X = P) (t : ℕ) : P * X ^ t = P := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, ← mul_assoc, ih, hPX]
lemma pow_sub_P {d : ℕ} (X P : Matrix (Fin d) (Fin d) ℂ) (hXP : X * P = P) (hPX : P * X = P)
    (hPP : P * P = P) (t : ℕ) : X ^ (t + 1) - P = (X - P) ^ (t + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ' (X - P), ← ih, mul_sub, sub_mul, sub_mul, ← pow_succ', hXP,
      P_mul_pow X P hPX, hPP]
    abel
lemma final_bound (M' l : ℕ) :
    ‖Cp k (M' + 1) l - Pp (2 * (M' + 1)) k‖ ≤ (1 - 1 / (2 : ℝ) ^ 53) ^ (l / 2) := by
  set δ : ℝ := 1 / (2 : ℝ) ^ 53
  set E := Lay k (M' + 1) 0
  set O := Lay k (M' + 1) 1
  set P := Pp (2 * (M' + 1)) k
  set W := Qp k (pairS (M' + 1) 1 (Fin.last M'))
  set X := O * E
  have hO : O = Ol k M' * W := by
    show Lay k (M' + 1) 1 = _
    unfold Lay Ol
    rw [List.finRange_succ_last, List.map_append, List.map_map, List.prod_append]
    simp [W]
    rfl
  have hWc : Commute (Ol k M') W := by
    apply Commute.list_prod_left
    intro A hA
    simp only [List.mem_map] at hA
    obtain ⟨p, _, rfl⟩ := hA
    exact Qp_commute k _ _ (pairS_disjoint _ _ _ _ (Fin.castSucc_lt_last p).ne)
  have hOlH : (Ol k M').IsHermitian := by
    apply list_prod_hermitian
    · intro A hA; simp only [List.mem_map] at hA; obtain ⟨p, _, rfl⟩ := hA; exact (Qp_spec k _).2
    · rw [List.pairwise_map]
      exact (List.nodup_finRange M').imp fun {p q} hpq =>
        Qp_commute k _ _ (pairS_disjoint _ _ _ _ (fun h => hpq (Fin.castSucc_injective _ h)))
  have hEH : E.IsHermitian := Lay_hermitian k _ _
  have hPH : P.IsHermitian := (Pp_spec k _).2
  have hPP : P * P = P := (Pp_spec k _).1
  have hWP : W * P = P := (Qp_P k _).1
  have hX : ‖X - P‖ ≤ 1 - δ := by
    have h1 : X - P = W * (Ol k M' * E - P) := by
      show O * E - P = _
      rw [hO, hWc.eq, mul_sub, hWP, mul_assoc]
    have h2 : Ol k M' * E - P = (E * Ol k M' - P)ᴴ := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hEH.eq, hOlH.eq, hPH.eq]
    rw [h1, h2]
    calc ‖W * (E * Ol k M' - P)ᴴ‖ ≤ ‖W‖ * ‖(E * Ol k M' - P)ᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * ‖(E * Ol k M' - P)ᴴ‖ := mul_le_mul_of_nonneg_right (Qp_norm k _) (norm_nonneg _)
      _ = ‖E * Ol k M' - P‖ := by rw [one_mul, Matrix.l2_opNorm_conjTranspose]
      _ ≤ 1 - δ := gap_bound k M'
  have hXP : X * P = P := by
    show O * E * P = P
    rw [mul_assoc, (Lay_P k _ _).1, (Lay_P k _ _).1]
  have hPX : P * X = P := by
    show P * (O * E) = P
    rw [← mul_assoc, (Lay_P k _ _).2, (Lay_P k _ _).2]
  have hCeven : ∀ t, Cp k (M' + 1) (2 * t) = X ^ t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      show Lay k (M' + 1) (2 * t + 1) * (Lay k (M' + 1) (2 * t) * Cp k (M' + 1) (2 * t)) = _
      rw [Lay_mod k _ (2 * t + 1), Lay_mod k _ (2 * t), ih, pow_succ', ← mul_assoc]
      congr 2 <;> congr 1 <;> omega
  have hδ : 0 ≤ 1 - δ := by
    have : δ ≤ 1 := by
      show 1 / (2 : ℝ) ^ 53 ≤ 1
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    linarith
  have hpow : ∀ t, ‖X ^ t - P‖ ≤ (1 - δ) ^ t := by
    intro t
    rcases t with _ | t
    · rw [pow_zero, pow_zero]
      apply norm_le_one_of_proj
      · rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hPP]; abel
      · show (1 - P)ᴴ = 1 - P
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH.eq]
    · rw [pow_sub_P X P hXP hPX hPP t]
      exact (norm_pow_le' _ (Nat.succ_pos t)).trans (pow_le_pow_left₀ (norm_nonneg _) hX _)
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' l
  · rw [hCeven, show 2 * t / 2 = t by omega]
    exact hpow t
  · have hC : Cp k (M' + 1) (2 * t + 1) = E * X ^ t := by
      show Lay k (M' + 1) (2 * t) * Cp k (M' + 1) (2 * t) = _
      rw [Lay_mod k _ (2 * t), hCeven]
      congr 2; omega
    rw [hC, show (2 * t + 1) / 2 = t by omega]
    have : E * X ^ t - P = E * (X ^ t - P) := by rw [mul_sub, (Lay_P k _ _).1]
    rw [this]
    calc ‖E * (X ^ t - P)‖ ≤ ‖E‖ * ‖X ^ t - P‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * ‖X ^ t - P‖ := mul_le_mul_of_nonneg_right (Lay_norm k _ _) (norm_nonneg _)
      _ = ‖X ^ t - P‖ := one_mul _
      _ ≤ _ := hpow t
end Iter
section Transfer
variable (k : ℕ)
lemma list_prod_submatrix {d : ℕ} {I : Type} [Fintype I] [DecidableEq I] (ι : I ≃ Fin d)
    (l : List (Matrix (Fin d) (Fin d) ℂ)) :
    (l.map fun A => A.submatrix ι ι).prod = l.prod.submatrix ι ι := by
  induction l with
  | nil => simp [Matrix.submatrix_one_equiv]
  | cons a t ih => rw [List.map_cons, List.prod_cons, List.prod_cons, ih, Matrix.submatrix_mul_equiv]
lemma intRep_eq_Cp (M l : ℕ) :
    intRep k (gateLaw M l) (circuitMat M l) = (Cp k M l).submatrix (eqv (2 * M) k) (eqv (2 * M) k) := by
  induction l with
  | zero =>
    have : circuitMat M 0 = fun _ => 1 := by funext g; simp [circuitMat]
    rw [this, intRep_one]
    exact (Matrix.submatrix_one_equiv (α := ℂ) (eqv (2 * M) k)).symm
  | succ l ih =>
    rw [intRep_circuit_succ, ih, intRep_layer]
    simp only [gate_intRep_eq]
    have := list_prod_submatrix (eqv (2 * M) k)
      ((List.finRange M).map fun p => Qp k (pairS M l p))
    rw [List.map_map] at this
    unfold pairS at this
    rw [show (Cp k M (l + 1)) = Lay k M l * Cp k M l from rfl,
      ← Matrix.submatrix_mul_equiv (Lay k M l) (Cp k M l) (eqv (2 * M) k) (eqv (2 * M) k) (eqv (2 * M) k)]
    congr 1
end Transfer
end BPT_F5G
open BPT_F5G in
theorem solution (M l k : ℕ) (hM : 1 ≤ M) :
    ‖Matrix.toEuclideanCLM (n := (Fin k → Bits (2 * M)) × (Fin k → Bits (2 * M))) (𝕜 := ℂ)
        (Matrix.of fun xy ab => twirlCoeff (circuitLaw M l) k xy.1 xy.2 ab.1 ab.2 -
          twirlCoeff (haarLaw (2 * M)) k xy.1 xy.2 ab.1 ab.2)‖ ≤
      (1 - 1 / (2 : ℝ) ^ 53) ^ (l / 2) := by
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have h : (Matrix.of fun (xy ab : Idx (2 * (M' + 1)) k) =>
      twirlCoeff (circuitLaw (M' + 1) l) k xy.1 xy.2 ab.1 ab.2 -
        twirlCoeff (haarLaw (2 * (M' + 1))) k xy.1 xy.2 ab.1 ab.2) =
      (Cp k (M' + 1) l - Pp (2 * (M' + 1)) k).submatrix (eqv (2 * (M' + 1)) k) (eqv (2 * (M' + 1)) k) := by
    ext ⟨x, y⟩ ⟨a, b⟩
    rw [Matrix.of_apply, twirlCoeff_circuit, twirlCoeff_haar, intRep_eq_Cp, haar_intRep_eq]
    rfl
  rw [h, norm_submatrix]
  exact final_bound k M' l
