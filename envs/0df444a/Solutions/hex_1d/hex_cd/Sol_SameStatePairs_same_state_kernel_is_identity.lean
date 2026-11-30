-- Prove2me | solution 1 for SameStatePairs.same_state_kernel_is_identity
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:07:12.747888+00:00
-- url     : https://prove2.me/submissions/bf1300cf-1f4c-4286-bc03-a6639ea4ffe4

import Mathlib
import Definitions.hex_6e.hex_de.Def_SameStatePairs_Basic

open Matrix

namespace SameStatePairs

theorem _root_.solution {Z : Type*} [Fintype Z] [DecidableEq Z] {k : ℕ}
    (p : Z → ℝ) (hp : ∀ z, 0 < p z) (hp1 : ∑ z, p z = 1) :
    worldKernel p (sameStateLaw p) = 1 ∧ markovOp p (sameStateLaw p) = 1 ∧
    (∀ h : Z → Fin k → ℝ, IsCentered p h → IsWhitened p h →
      hardOmega p h = 0 ∧ pairLoss (sameStateLaw p) h = 0) ∧
    (∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (worldKernel p (sameStateLaw p))) μ →
      μ = 1) ∧
    (1 ≤ k → k + 1 < Fintype.card Z →
      ∀ V : Submodule ℝ (Z → ℝ), V ≤ centeredSpace p → Module.finrank ℝ V = k →
        ∃ h : Z → Fin k → ℝ, IsGlobalMin p (sameStateLaw p) h ∧ coordSpan h = V) ∧
    (k + 1 = Fintype.card Z →
      (∀ h : Z → Fin k → ℝ, IsGlobalMin p (sameStateLaw p) h → coordSpan h = centeredSpace p) ∧
      (∀ h h' : Z → Fin k → ℝ, IsGlobalMin p (sameStateLaw p) h →
        IsGlobalMin p (sameStateLaw p) h' →
        ∃ Q : Matrix.orthogonalGroup (Fin k) ℝ, ∀ z, h' z = rot Q (h z))) ∧
    (1 ≤ k → k + 1 < Fintype.card Z →
      ¬ ∀ h h' : Z → Fin k → ℝ, IsGlobalMin p (sameStateLaw p) h →
        IsGlobalMin p (sameStateLaw p) h' →
        ∃ Q : Matrix.orthogonalGroup (Fin k) ℝ, ∀ z, h' z = rot Q (h z)) := by
  classical
  have kerId : worldKernel p (sameStateLaw p) = 1 := by
    ext i j
    by_cases e : i = j
    · subst j
      simp [worldKernel, sameStateLaw, Real.sqrt_mul_self (hp i).le, (hp i).ne']
    · simp [worldKernel, sameStateLaw, Matrix.one_apply, e]
  have markId : markovOp p (sameStateLaw p) = 1 := by
    ext i j
    by_cases e : i = j <;> simp [markovOp, sameStateLaw, Matrix.one_apply, e, (hp i).ne', (hp j).ne']
  have loss (h : Z → Fin k → ℝ) : pairLoss (sameStateLaw p) h = 0 := by
    unfold pairLoss sameStateLaw
    refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun z' _ => ?_
    split_ifs with hz
    · subst hz
      simp [sqNorm]
    · simp
  have minim (h : Z → Fin k → ℝ) (hc : IsCentered p h) (hw : IsWhitened p h) :
      IsGlobalMin p (sameStateLaw p) h := ⟨hc, hw, fun g _ _ => by rw [loss, loss]⟩
  have dimC : Module.finrank ℝ (centeredSpace p) + 1 = Fintype.card Z := by
    have hn : dotProductBilin ℝ ℝ p ≠ 0 := by
      intro hz
      have h := LinearMap.congr_fun hz (fun _ => 1)
      change ∑ z, p z * 1 = 0 at h
      simp [hp1] at h
    unfold centeredSpace
    rw [← Module.finrank_pi ℝ (ι := Z)]
    first
    | exact Module.Dual.finrank_ker_add_one_of_ne_zero hn
    | convert! Module.Dual.finrank_ker_add_one_of_ne_zero hn using 1
  have gram (h : Z → Fin k → ℝ) (hw : IsWhitened p h) :
      (Matrix.of h)ᵀ * Matrix.diagonal p * Matrix.of h = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← hw i j]
    apply Finset.sum_congr rfl
    intro z _
    rw [Matrix.mul_diagonal]
    change h z i * p z * h z j = p z * h z i * h z j
    ring
  have dimH (h : Z → Fin k → ℝ) (hw : IsWhitened p h) :
      Module.finrank ℝ (coordSpan h) = k := by
    change Module.finrank ℝ (Submodule.span ℝ (Set.range (Matrix.of h).col)) = k
    rw [← Matrix.rank_eq_finrank_span_cols]
    have lo := Matrix.rank_mul_le_right ((Matrix.of h)ᵀ * Matrix.diagonal p) (Matrix.of h)
    rw [gram h hw, Matrix.rank_one, Fintype.card_fin] at lo
    exact le_antisymm (by simpa using (Matrix.of h).rank_le_card_width) lo
  have realize (V : Submodule ℝ (Z → ℝ)) (hV : V ≤ centeredSpace p)
      (hd : Module.finrank ℝ V = k) : ∃ h : Z → Fin k → ℝ,
      IsGlobalMin p (sameStateLaw p) h ∧ coordSpan h = V := by
    let L : V →ₗ[ℝ] EuclideanSpace ℝ Z :=
      { toFun := fun v => WithLp.toLp 2 (fun z => Real.sqrt (p z) * v.val z)
        map_add' := fun v w => by ext z; simp [mul_add]
        map_smul' := fun c v => by ext z; simp [mul_left_comm] }
    have inj : Function.Injective L := by
      intro v w h
      apply Subtype.ext
      funext z
      exact mul_left_cancel₀ (Real.sqrt_pos.mpr (hp z)).ne'
        (congrArg (fun a : EuclideanSpace ℝ Z => a z) h)
    let E := LinearEquiv.ofInjective L inj
    have hd' : Module.finrank ℝ (LinearMap.range L) = k := E.finrank_eq.symm.trans hd
    let b := (stdOrthonormalBasis ℝ (LinearMap.range L)).reindex (finCongr hd')
    let c := b.toBasis.map E.symm
    let h : Z → Fin k → ℝ := fun z i => (c i).val z
    have hc : IsCentered p h := fun i => hV (c i).property
    have hw : IsWhitened p h := by
      intro i j
      have eval (a : Fin k) (z : Z) : (b a).val z = Real.sqrt (p z) * h z a := by
        change (b a).val z = (E (E.symm (b a))).val z
        rw [E.apply_symm_apply]
      rw [← b.inner_eq_ite i j, Submodule.coe_inner, PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro z _
      simp only [Real.inner_apply, eval]
      have hs := Real.sq_sqrt (hp z).le
      calc
        _ = Real.sqrt (p z) ^ 2 * h z i * h z j := by rw [hs]
        _ = _ := by ring
    refine ⟨h, minim h hc hw, ?_⟩
    apply (Submodule.span_range_subtype_eq_top_iff V (fun i => (c i).property)).mp
    exact c.span_eq
  refine ⟨kerId, markId, fun h hc hw => ⟨by simp [hardOmega, hc, hw], loss h⟩, ?_, ?_⟩
  · intro μ hμ
    rw [kerId, Matrix.toLin'_one] at hμ
    obtain ⟨v, hv, hn⟩ := hμ.exists_hasEigenvector
    have he := Module.End.mem_eigenspace_iff.mp hv
    have hs : (μ - 1) • v = 0 := by rw [sub_smul, one_smul, ← he, LinearMap.id_apply, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_right hn)
  · refine ⟨fun _ _ => realize, ?_, ?_⟩
    · intro hd
      have full (h : Z → Fin k → ℝ) (hm : IsGlobalMin p (sameStateLaw p) h) :
          coordSpan h = centeredSpace p := by
        apply Submodule.eq_of_le_of_finrank_eq
        · apply Submodule.span_le.mpr
          rintro _ ⟨i, rfl⟩
          exact hm.1 i
        · rw [dimH h hm.2.1]
          omega
      refine ⟨full, ?_⟩
      intro h g hh hg
      let A := Matrix.of h
      let B := Matrix.of g
      have coeff (i : Fin k) : ∃ u, A.mulVecLin u = B.col i := by
        change B.col i ∈ LinearMap.range A.mulVecLin
        rw [Matrix.range_mulVecLin]
        change B.col i ∈ coordSpan h
        rw [full h hh, ← full g hg]
        exact Submodule.subset_span ⟨i, rfl⟩
      choose u hu using coeff
      let C := Matrix.of u
      have eqB : A * Cᵀ = B := by
        ext z i
        exact congrFun (hu i) z
      have ort : C * Cᵀ = 1 := by
        calc
          C * Cᵀ = C * ((Aᵀ * Matrix.diagonal p * A) * Cᵀ) := by rw [gram h hh.2.1, Matrix.one_mul]
          _ = Bᵀ * Matrix.diagonal p * B := by rw [← eqB, Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
          _ = 1 := gram g hg.2.1
      refine ⟨⟨C, (Matrix.mem_orthogonalGroup_iff _ _).2 ort⟩, fun z => ?_⟩
      funext i
      simpa [rot, Matrix.mulVec, dotProduct, C, Matrix.of_apply, mul_comm, Matrix.mulVecLin_apply, Matrix.col, A, B] using (congrFun (hu i) z).symm
    · intro hk hd allRot
      have exists_orthonormal (p : Z → ℝ) (hp : ∀ z, 0 < p z)
          (m : ℕ) (hm : m + 1 ≤ Fintype.card Z) :
          ∃ e : Fin m → Z → ℝ, (∀ a, ∑ z, p z * e a z = 0) ∧
            ∀ a b, ∑ z, p z * e a z * e b z = if a = b then 1 else 0 := by
        classical
        let s : EuclideanSpace ℝ Z := WithLp.toLp 2 (fun z => Real.sqrt (p z))
        have hZ : Nonempty Z := Fintype.card_pos_iff.1 (by omega)
        obtain ⟨z₀⟩ := hZ
        have hs : s ≠ 0 := by
          intro h
          have := congrArg (fun x : EuclideanSpace ℝ Z => x z₀) h
          simp only [s] at this
          have h2 : Real.sqrt (p z₀) = 0 := by simpa using this
          exact (Real.sqrt_pos.2 (hp z₀)).ne' h2
        have hW : Module.finrank ℝ (Submodule.span ℝ {s})ᗮ + 1 = Fintype.card Z := by
          have := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {s})
          rw [finrank_span_singleton hs, finrank_euclideanSpace] at this
          omega
        let b := stdOrthonormalBasis ℝ (Submodule.span ℝ {s})ᗮ
        let idx : Fin m → Fin (Module.finrank ℝ (Submodule.span ℝ {s})ᗮ) := fun a => ⟨a, by omega⟩
        have hidx : Function.Injective idx := fun a a' h => by
          simp only [idx, Fin.mk.injEq] at h; exact Fin.ext h
        let v : Fin m → EuclideanSpace ℝ Z := fun a => (b (idx a) : EuclideanSpace ℝ Z)
        have hinner : ∀ x y : EuclideanSpace ℝ Z, inner ℝ x y = ∑ z, x z * y z := by
          intro x y
          simp only [PiLp.inner_apply]
          exact Finset.sum_congr rfl fun z _ => by simp [mul_comm]
        have horth : ∀ a, ∑ z, Real.sqrt (p z) * v a z = 0 := by
          intro a
          have hmem : (v a) ∈ (Submodule.span ℝ {s})ᗮ := (b (idx a)).2
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hinner] at hmem
          simpa [s] using hmem
        have hon : ∀ a a', ∑ z, v a z * v a' z = if a = a' then 1 else 0 := by
          intro a a'
          rw [← hinner]
          simp only [v]
          rw [← Submodule.coe_inner, b.inner_eq_ite]
          simp only [hidx.eq_iff]
        refine ⟨fun a z => v a z / Real.sqrt (p z), fun a => ?_, fun a a' => ?_⟩
        · rw [← horth a]
          refine Finset.sum_congr rfl fun z _ => ?_
          have key : ∀ c x : ℝ, c ≠ 0 → c ^ 2 * (x / c) = c * x := by
            intro c x hc; field_simp
          have := key (Real.sqrt (p z)) (v a z) (Real.sqrt_pos.2 (hp z)).ne'
          rwa [Real.sq_sqrt (hp z).le] at this
        · rw [← hon a a']
          refine Finset.sum_congr rfl fun z _ => ?_
          have key : ∀ c x y : ℝ, c ≠ 0 → c ^ 2 * (x / c) * (y / c) = x * y := by
            intro c x y hc; field_simp
          have := key (Real.sqrt (p z)) (v a z) (v a' z) (Real.sqrt_pos.2 (hp z)).ne'
          rwa [Real.sq_sqrt (hp z).le] at this
      obtain ⟨e, ec, ew⟩ := exists_orthonormal p hp (k + 1) (by omega)
      let f : Z → Fin k → ℝ := fun z i => e i.castSucc z
      let g : Z → Fin k → ℝ := fun z i => e i.succ z
      have hf := minim f (fun i => ec _) (fun i j => by simp [f, ew])
      have hg := minim g (fun i => ec _) (fun i j => by simp [g, ew])
      obtain ⟨Q, hQ⟩ := allRot f g hf hg
      let j : Fin k := ⟨k - 1, by omega⟩
      have cross (i : Fin k) : ∑ z, p z * g z j * f z i = 0 := by
        change ∑ z, p z * e j.succ z * e i.castSucc z = 0
        rw [ew, if_neg]
        intro h
        have := congrArg Fin.val h
        simp [j] at this
        omega
      have ht : ∑ z, p z * g z j * g z j = 0 := by
        calc
          _ = ∑ z, ∑ i, (Q : Matrix (Fin k) (Fin k) ℝ) j i * (p z * g z j * f z i) := by
            apply Finset.sum_congr rfl
            intro z _
            conv_lhs => rhs; rw [hQ z]
            simp only [rot, Matrix.mulVec, dotProduct, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by rw [Finset.sum_comm]; simp [← Finset.mul_sum, cross]
      have := hg.2.1 j j
      simp [ht] at this

end SameStatePairs
