-- Prove2me | solution 1 for SameStatePairs.top_k_rank_deficient
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:18:42.375812+00:00
-- url     : https://prove2.me/submissions/23a2601d-4766-4147-819e-e9dadd802d09

import Mathlib
import Definitions.hex_6e.hex_de.Def_SameStatePairs_Basic

open Matrix

namespace SameStatePairs

theorem _root_.solution {Z X : Type*} [Fintype Z] [Fintype X] [DecidableEq X] {k : ℕ}
    (p : Z → ℝ) (hp : ∀ z, 0 < p z) (hp1 : ∑ z, p z = 1)
    (κ : Z → X → ℝ) (hκ : IsChannel κ) (hX : ∀ x, 0 < obsLaw p κ x) (hk : 1 ≤ k) :
    (obsRank p κ < k → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∑ i ∈ Finset.Icc 1 k, obsEig p κ i =
        ∑ i ∈ (Finset.Icc 1 (Fintype.card X - 1)).filter (fun i => 0 < obsEig p κ i),
          obsEig p κ i) ∧
      (∀ f : X → Fin k → ℝ, IsGlobalMin (obsLaw p κ) (mixPairLaw p κ ε) f →
        posSpace p κ ≤ coordSpan f ∧
        ∃ W : Submodule ℝ (X → ℝ), W ≤ obsKerSpace p κ ∧
          Module.finrank ℝ W = k - obsRank p κ ∧ coordSpan f = posSpace p κ ⊔ W) ∧
      (∀ W : Submodule ℝ (X → ℝ), W ≤ obsKerSpace p κ → Module.finrank ℝ W = k - obsRank p κ →
        ∃ f : X → Fin k → ℝ, IsGlobalMin (obsLaw p κ) (mixPairLaw p κ ε) f ∧
          coordSpan f = posSpace p κ ⊔ W)) ∧
    (∀ f : X → Fin k → ℝ, IsCentered (obsLaw p κ) f → IsWhitened (obsLaw p κ) f →
      pairLoss (mixPairLaw p κ 0) f = 2 * k) := by
  classical
  have pairLoss_expand  {k : ℕ} (π : X → X → ℝ)
      (h : X → Fin k → ℝ) :
      pairLoss π h = ∑ i, (∑ a, (∑ a', π a a') * (h a i * h a i) +
        ∑ a', (∑ a, π a a') * (h a' i * h a' i) -
        2 * ∑ a, ∑ a', π a a' * h a i * h a' i) := by
    have e1 : pairLoss π h = ∑ i, ∑ a, ∑ a', π a a' * (h a i - h a' i) ^ 2 := by
      simp only [pairLoss, sqNorm, Pi.sub_apply, Finset.mul_sum]
      exact (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm
    rw [e1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e2 : ∀ a a', π a a' * (h a i - h a' i) ^ 2 =
        π a a' * (h a i * h a i) + π a a' * (h a' i * h a' i) - 2 * (π a a' * h a i * h a' i) := by
      intro a a'; ring
    simp only [e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 2
    rw [Finset.sum_comm]

  have expansion {k : ℕ}
      (p : Z → ℝ) (hp : ∀ z, 0 < p z) (hp1 : ∑ z, p z = 1)
      (κ : Z → X → ℝ) (hκ : IsChannel κ) (hX : ∀ x, 0 < obsLaw p κ x)
      (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
      (f : X → Fin k → ℝ) (hfc : IsCentered (obsLaw p κ) f) (hfw : IsWhitened (obsLaw p κ) f) :
      pairLoss (mixPairLaw p κ ε) f = 2 * k - 2 * ε * topQuad p κ f := by
    have hsumX : ∑ x, obsLaw p κ x = 1 := by
      simp only [obsLaw]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hκ.2, mul_one, hp1]
    have hrowS : ∀ x, ∑ x', sameStatePairLaw p κ x x' = obsLaw p κ x := by
      intro x
      simp only [sameStatePairLaw, obsLaw]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hκ.2, mul_one]
    have hsymS : ∀ x x', sameStatePairLaw p κ x x' = sameStatePairLaw p κ x' x := by
      intro x x'
      simp only [sameStatePairLaw]
      exact Finset.sum_congr rfl fun z _ => by ring
    have hrow : ∀ x, ∑ x', mixPairLaw p κ ε x x' = obsLaw p κ x := by
      intro x
      simp only [mixPairLaw, Finset.sum_add_distrib, ← Finset.mul_sum, hrowS, hsumX]
      ring
    have hcol : ∀ x', ∑ x, mixPairLaw p κ ε x x' = obsLaw p κ x' := by
      intro x'
      rw [← hrow x']
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [mixPairLaw, hsymS x x']
      ring
    have hnorm : ∀ i, ∑ a, obsLaw p κ a * (f a i * f a i) = 1 := by
      intro i
      have := hfw i i
      simp only [if_true] at this
      rw [← this]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hcross : ∀ i, ∑ a, ∑ a', mixPairLaw p κ ε a a' * f a i * f a' i =
        ε * ∑ a, ∑ a', sameStatePairLaw p κ a a' * f a i * f a' i := by
      intro i
      have hc : ∑ a, obsLaw p κ a * f a i = 0 := hfc i
      have : ∀ a a', mixPairLaw p κ ε a a' * f a i * f a' i =
          ε * (sameStatePairLaw p κ a a' * f a i * f a' i) +
            (1 - ε) * ((obsLaw p κ a * f a i) * (obsLaw p κ a' * f a' i)) := by
        intro a a'; simp only [mixPairLaw]; ring
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hc]
      ring
    have htop : topQuad p κ f = ∑ i, ∑ a, ∑ a', sameStatePairLaw p κ a a' * f a i * f a' i := by
      simp only [topQuad, sameStateOp, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun a' _ => ?_
      have := (hX a).ne'
      field_simp
    rw [pairLoss_expand]
    simp only [hrow, hcol, hnorm, hcross, htop]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  let D := Matrix.diagonal fun x => Real.sqrt (obsLaw p κ x)
  let I := Matrix.diagonal fun x => (Real.sqrt (obsLaw p κ x))⁻¹
  let T := sameStateOp p κ
  let F : Matrix X Z ℝ := fun x z =>
    Real.sqrt (p z) * κ z x / Real.sqrt (obsLaw p κ x)
  have invD : I * D = 1 := by
    ext x y
    by_cases h : x = y
    · subst y
      simp [I, D, Matrix.diagonal_mul, (Real.sqrt_pos.mpr (hX x)).ne']
    · simp [I, D, Matrix.diagonal_mul, Matrix.diagonal_apply, h, Matrix.one_apply]
  have similar : D * T * I = F * Fᵀ := by
    ext x y
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_apply]
    change Real.sqrt (obsLaw p κ x) * (sameStatePairLaw p κ x y / obsLaw p κ x) *
      (Real.sqrt (obsLaw p κ y))⁻¹ = ∑ z, F x z * F y z
    simp only [sameStatePairLaw, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    dsimp only [F]
    have hx := (Real.sqrt_pos.mpr (hX x)).ne'
    have hy := (Real.sqrt_pos.mpr (hX y)).ne'
    have alg (a b c u v : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
        a * (c ^ 2 * u * v / a ^ 2) * b⁻¹ = c * u / a * (c * v / b) := by
      field_simp
      <;> ring
    simpa only [Real.sq_sqrt (hp z).le, Real.sq_sqrt (hX x).le] using
      alg (Real.sqrt (obsLaw p κ x)) (Real.sqrt (obsLaw p κ y)) (Real.sqrt (p z))
        (κ z x) (κ z y) hx hy
  have poly : T.charpoly = (F * Fᵀ).charpoly := by
    rw [← similar, Matrix.mul_assoc, Matrix.charpoly_mul_comm D (T * I),
      Matrix.mul_assoc, invD, Matrix.mul_one]
  have psd : (F * Fᵀ).PosSemidef := by
    simpa using Matrix.posSemidef_self_mul_conjTranspose F
  have sorted : T.charpoly.roots.sort (· ≥ ·) = List.ofFn psd.isHermitian.eigenvalues₀ := by
    rw [poly]
    simpa using psd.isHermitian.sort_roots_charpoly_eq_eigenvalues₀
  have rowSum (x : X) : ∑ y, T x y = 1 := by
    simp only [T, sameStateOp, ← Finset.sum_div, sameStatePairLaw]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hκ.2, mul_one]
    exact div_self (hX x).ne'
  have constant : T *ᵥ (fun _ => 1) = fun _ => 1 := by
    ext x
    simpa [Matrix.mulVec, dotProduct] using rowSum x
  have contract (μ : ℝ) (hμ : Module.End.HasEigenvalue (Matrix.toLin' T) μ) : |μ| ≤ 1 := by
    obtain ⟨v, hv, hn⟩ := hμ.exists_hasEigenvector
    obtain ⟨a, ha⟩ : ∃ a : X, v a ≠ 0 := by
      by_contra! h
      exact hn (funext h)
    obtain ⟨b, _, hb⟩ := Finset.univ.exists_max_image (fun x => |v x|) ⟨a, Finset.mem_univ _⟩
    have pos : 0 < |v b| := (abs_pos.mpr ha).trans_le (hb a (Finset.mem_univ _))
    have nn (x y : X) : 0 ≤ T x y := div_nonneg
      (Finset.sum_nonneg fun z _ => mul_nonneg (mul_nonneg (hp z).le (hκ.1 z x)) (hκ.1 z y))
      (hX x).le
    have eqb : (∑ y, T b y * v y) = μ * v b :=
      congrFun (Module.End.mem_eigenspace_iff.mp hv) b
    apply (mul_le_mul_iff_left₀ pos).mp
    calc
      |μ| * |v b| = |∑ y, T b y * v y| := by rw [eqb, abs_mul]
      _ ≤ ∑ y, |T b y * v y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y, T b y * |v b| := Finset.sum_le_sum fun y _ => by
        rw [abs_mul, abs_of_nonneg (nn b y)]
        exact mul_le_mul_of_nonneg_left (hb y (Finset.mem_univ _)) (nn b y)
      _ = 1 * |v b| := by rw [← Finset.sum_mul, rowSum]
  have adaptBasis {ι : Type} [Fintype ι]
      (L : EuclideanSpace ℝ X →ₗ[ℝ] EuclideanSpace ℝ X) (hs : L.IsSymmetric)
      (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ X)) (v : ι → ℝ)
      (eig : ∀ i, b i ∈ Module.End.eigenspace L (v i)) (j : ι)
      (s : EuclideanSpace ℝ X) (hn : ‖s‖ = 1) (he : s ∈ Module.End.eigenspace L (v j)) :
      ∃ c : OrthonormalBasis ι ℝ (EuclideanSpace ℝ X), c j = s ∧
        ∀ i, c i ∈ Module.End.eigenspace L (v i) := by
    let u := b j - s
    let H := (ℝ ∙ u)ᗮ
    have hu : u ∈ Module.End.eigenspace L (v j) := Submodule.sub_mem _ (eig j) he
    refine ⟨b.map H.reflection, ?_, ?_⟩
    · rw [OrthonormalBasis.map_apply]
      exact Submodule.reflection_sub ((b.orthonormal.1 j).trans hn.symm)
    · intro i
      rw [OrthonormalBasis.map_apply]
      by_cases h : v j = v i
      · change (ℝ ∙ u)ᗮ.reflection (b i) ∈ _
        rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
        rw [h] at hu
        rw [two_smul]
        exact Submodule.neg_mem _ (Submodule.sub_mem _
          (Submodule.add_mem _ (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ hu)) (eig i))
      · have orth := hs.orthogonalFamily_eigenspaces h
            (⟨u, hu⟩ : Module.End.eigenspace L (v j))
            (⟨b i, eig i⟩ : Module.End.eigenspace L (v i))
        have mem : b i ∈ H := by
          apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
          exact orth
        rw [Submodule.reflection_mem_subspace_eq_self mem]
        exact eig i
  have massX : ∑ x, obsLaw p κ x = 1 := by
    simp only [obsLaw]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hκ.2, mul_one, hp1]
  have cardpos : 0 < Fintype.card X := by
    by_contra! h
    haveI := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp at massX
  let j₀ : Fin (Fintype.card X) := ⟨0, cardpos⟩
  let vals := psd.isHermitian.eigenvalues₀
  have spec (μ : ℝ) : Module.End.HasEigenvalue T.toLin' μ ↔ μ ∈ Set.range vals := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
      ← Polynomial.mem_roots T.charpoly_monic.ne_zero, ← Multiset.mem_sort (r := (· ≥ ·)),
      sorted, List.mem_ofFn']
  have firstVal : vals j₀ = 1 := by
    have nc : (fun _ : X => (1 : ℝ)) ≠ 0 := by
      obtain ⟨x⟩ := Fintype.card_pos_iff.mp cardpos
      exact fun h => one_ne_zero (congrFun h x)
    have hc : Module.End.HasEigenvalue T.toLin' 1 :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr
        (by simpa using constant), nc⟩
    obtain ⟨i, hi⟩ := (spec 1).mp hc
    have lo : vals i ≤ vals j₀ := psd.isHermitian.eigenvalues₀_antitone (Nat.zero_le _)
    have up := contract _ ((spec _).mpr ⟨j₀, rfl⟩)
    linarith [le_abs_self (vals j₀)]
  let L := (F * Fᵀ).toEuclideanLin
  let s : EuclideanSpace ℝ X := WithLp.toLp 2 (fun x => Real.sqrt (obsLaw p κ x))
  have snorm : ‖s‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, PiLp.inner_apply]
    simp only [s, PiLp.toLp_apply, Real.inner_apply, Real.mul_self_sqrt (hX _).le]
    simpa using congrArg Real.sqrt massX
  have Dconst : D *ᵥ (fun _ => (1 : ℝ)) = ⇑s := by
    ext x
    simp [D, Matrix.mulVec_diagonal, s]
  have seig : s ∈ Module.End.eigenspace L (vals j₀) := by
    rw [Module.End.mem_eigenspace_iff, firstVal, one_smul]
    apply WithLp.ofLp_injective 2
    change (F * Fᵀ) *ᵥ ⇑s = ⇑s
    rw [← Dconst, Matrix.mulVec_mulVec, ← similar, Matrix.mul_assoc _ I D,
      invD, Matrix.mul_one, ← Matrix.mulVec_mulVec, constant]
  have Lsym : L.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr psd.isHermitian
  obtain ⟨basis, basisFirst, basisEig⟩ := adaptBasis L Lsym
    (Lsym.eigenvectorBasis finrank_euclideanSpace) vals
    (fun i => (Lsym.hasEigenvector_eigenvectorBasis finrank_euclideanSpace i).1)
    j₀ s snorm seig
  let liftV (u : X → ℝ) : EuclideanSpace ℝ X := WithLp.toLp 2 (D *ᵥ u)
  let coords (u : X → ℝ) := basis.repr (liftV u)
  have liftInner (u v : X → ℝ) : inner ℝ (liftV u) (liftV v) =
      ∑ x, obsLaw p κ x * u x * v x := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro x _
    simp only [liftV, PiLp.toLp_apply, D, Matrix.mulVec_diagonal, Real.inner_apply]
    calc
      _ = Real.sqrt (obsLaw p κ x) ^ 2 * u x * v x := by ring
      _ = _ := by rw [Real.sq_sqrt (hX x).le]
  have liftIntertwine (u : X → ℝ) : L (liftV u) = liftV (T *ᵥ u) := by
    apply WithLp.ofLp_injective 2
    change (F * Fᵀ) *ᵥ (D *ᵥ u) = D *ᵥ (T *ᵥ u)
    rw [Matrix.mulVec_mulVec, ← similar, Matrix.mul_assoc _ I D, invD,
      Matrix.mul_one, Matrix.mulVec_mulVec]
  have coordEig (u : X → ℝ) (i : Fin (Fintype.card X)) :
      coords (T *ᵥ u) i = vals i * coords u i := by
    simp only [coords, OrthonormalBasis.repr_apply_apply, ← liftIntertwine,
      ← Lsym (basis i) (liftV u), Module.End.mem_eigenspace_iff.mp (basisEig i),
      real_inner_smul_left]
  have coordGram (u v : X → ℝ) :
      ∑ i, coords u i * coords v i = ∑ x, obsLaw p κ x * u x * v x := by
    rw [← liftInner]
    calc
      _ = inner ℝ (coords u) (coords v) := by
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = _ := basis.repr.inner_map_map _ _
  have quadExpansion (f : X → Fin k → ℝ) :
      topQuad p κ f = ∑ i, (∑ j, coords (fun x => f x j) i ^ 2) * vals i := by
    unfold topQuad
    change (∑ j, ∑ x, obsLaw p κ x * f x j * (T *ᵥ (fun x => f x j)) x) = _
    simp_rw [← coordGram (fun x => f x _) (T *ᵥ _), coordEig]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have firstCoord (u : X → ℝ) : coords u j₀ = ∑ x, obsLaw p κ x * u x := by
    change basis.repr (liftV u) j₀ = _
    rw [basis.repr_apply_apply, basisFirst]
    have eqs : liftV (fun _ => 1) = s := WithLp.ofLp_injective 2 Dconst
    simpa [← eqs] using liftInner (fun _ => 1) u
  let phi (i : Fin (Fintype.card X)) := I *ᵥ ⇑(basis i)
  have phiLift (i : Fin (Fintype.card X)) : liftV (phi i) = basis i := by
    apply WithLp.ofLp_injective 2
    change D *ᵥ (I *ᵥ ⇑(basis i)) = _
    rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp invD, Matrix.one_mulVec]
  have coordPhi (i j : Fin (Fintype.card X)) :
      coords (phi i) j = if i = j then 1 else 0 := by
    change basis.repr (liftV (phi i)) j = _
    rw [basis.repr_apply_apply, phiLift, basis.inner_eq_ite]
    split_ifs <;> simp_all only [eq_comm, not_true_eq_false, not_false_eq_true]
  have competitor (ix : Fin k ↪ Fin (Fintype.card X)) (nz : ∀ j, ix j ≠ j₀) :
      let g := fun x j => phi (ix j) x
      IsCentered (obsLaw p κ) g ∧ IsWhitened (obsLaw p κ) g := by
    constructor
    · intro i
      rw [← firstCoord (phi (ix i)), coordPhi, if_neg (nz i)]
    · intro i j
      change (∑ x, obsLaw p κ x * phi (ix i) x * phi (ix j) x) = _
      rw [← liftInner, phiLift, phiLift, basis.inner_eq_ite]
      simp
  let E : (X → ℝ) ≃ₗ[ℝ] (Fin (Fintype.card X) → ℝ) :=
    { toFun := fun u => ⇑(coords u)
      invFun := fun c => I *ᵥ ⇑(basis.repr.symm (WithLp.toLp 2 c))
      left_inv := by
        intro u
        change I *ᵥ ⇑(basis.repr.symm (basis.repr (liftV u))) = u
        rw [basis.repr.symm_apply_apply]
        change I *ᵥ (D *ᵥ u) = u
        rw [Matrix.mulVec_mulVec, invD, Matrix.one_mulVec]
      right_inv := by
        intro c
        let v := basis.repr.symm (WithLp.toLp 2 c)
        have h : liftV (I *ᵥ ⇑v) = v := by
          apply WithLp.ofLp_injective 2
          change D *ᵥ (I *ᵥ ⇑v) = _
          rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp invD, Matrix.one_mulVec]
        change ⇑(basis.repr (liftV (I *ᵥ ⇑v))) = c
        rw [h, basis.repr.apply_symm_apply]
      map_add' := by
        intro u v
        have h : liftV (u + v) = liftV u + liftV v :=
          congrArg (WithLp.toLp 2) (Matrix.mulVec_add D u v)
        change ⇑(basis.repr (liftV (u + v))) = _
        rw [h, map_add]
        rfl
      map_smul' := by
        intro a u
        have h : liftV (a • u) = a • liftV u :=
          congrArg (WithLp.toLp 2) (Matrix.mulVec_smul D a u)
        change ⇑(basis.repr (liftV (a • u))) = _
        rw [h, map_smul]
        rfl }
  have Ephi (i : Fin (Fintype.card X)) : E (phi i) = Pi.single i 1 := by
    ext j
    change coords (phi i) j = _
    rw [coordPhi]
    by_cases h : i = j
    · subst j; simp
    · simp [h, Pi.single_eq_of_ne (Ne.symm h)]
  have reconstruct (u : X → ℝ) : ∑ i, E u i • phi i = u := by
    apply E.injective
    rw [map_sum]
    simp only [map_smul, Ephi]
    ext j
    simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply]
  have spectralMem (P : ℝ → Prop) (u : X → ℝ) :
      u ∈ (⨆ μ : ℝ, ⨆ _ : P μ, Module.End.eigenspace T.toLin' μ) ↔
        ∀ i, ¬ P (vals i) → E u i = 0 := by
    constructor
    · intro hu i hi
      let l := (LinearMap.proj i : (Fin (Fintype.card X) → ℝ) →ₗ[ℝ] ℝ).comp E.toLinearMap
      suffices hh : (⨆ μ : ℝ, ⨆ _ : P μ, Module.End.eigenspace T.toLin' μ) ≤ LinearMap.ker l from hh hu
      refine iSup_le fun μ => iSup_le fun hμ v hv => ?_
      have eq := congrFun (congrArg E (Module.End.mem_eigenspace_iff.mp hv)) i
      rw [map_smul] at eq
      change coords (T *ᵥ v) i = μ * coords v i at eq
      rw [coordEig] at eq
      exact (mul_eq_zero.mp (show (vals i - μ) * coords v i = 0 by rw [sub_mul, eq, sub_self])).resolve_left
        (sub_ne_zero.mpr fun h => hi (h ▸ hμ))
    · intro hu
      rw [← reconstruct u]
      apply Submodule.sum_mem
      intro i _
      by_cases hi : P (vals i)
      · apply Submodule.smul_mem
        apply (le_iSup_of_le (vals i) (le_iSup (fun _ : P (vals i) => Module.End.eigenspace T.toLin' (vals i)) hi) :
          Module.End.eigenspace T.toLin' (vals i) ≤ _)
        apply Module.End.mem_eigenspace_iff.mpr
        apply E.injective
        rw [map_smul]
        ext j
        change coords (T *ᵥ phi i) j = vals i * coords (phi i) j
        rw [coordEig, coordPhi]
        split_ifs with h
        · rw [h]
        · simp
      · rw [hu i hi, zero_smul]
        exact Submodule.zero_mem _
  have projectionWeights {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hA : Aᵀ * A = 1) :
      let P := A * Aᵀ
      (∑ x, P x x) = n ∧
      ∀ x, 0 ≤ P x x ∧ P x x ≤ 1 ∧
        (P x x = 0 → ∀ j, A x j = 0) ∧
        (P x x = 1 → Pi.single x 1 ∈ LinearMap.range A.mulVecLin) := by
    let P := A * Aᵀ
    let R := 1 - P
    have idem : P * P = P := by
      change A * Aᵀ * (A * Aᵀ) = _
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, hA, Matrix.one_mul]
    have rsym : Rᵀ = R := by simp [R, P, Matrix.transpose_sub, Matrix.transpose_mul]
    have rid : R * R = R := by simp [R, Matrix.sub_mul, Matrix.mul_sub, idem]
    have rdiag (x : Fin m) : (R.col x) ⬝ᵥ (R.col x) = 1 - P x x := by
      calc
        _ = (Rᵀ * R) x x := rfl
        _ = _ := by rw [rsym, rid]; simp [R]
    constructor
    · change (A * Aᵀ).trace = _
      rw [Matrix.trace_mul_comm, hA]
      simp
    · intro x
      have pd : P x x = (A x) ⬝ᵥ (A x) := rfl
      have nn (v : Fin m → ℝ) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      change 0 ≤ P x x ∧ _
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [pd]
        exact Finset.sum_nonneg fun j _ => mul_self_nonneg (A x j)
      · linarith [nn (R.col x), rdiag x]
      · intro hz j
        exact congrFun (dotProduct_self_eq_zero.mp (pd.symm.trans hz)) j
      · intro ho
        change P x x = 1 at ho
        have zr : R.col x = 0 := dotProduct_self_eq_zero.mp (by rw [rdiag, ho, sub_self])
        refine ⟨Aᵀ.col x, ?_⟩
        funext y
        have z := congrFun zr y
        change (1 : Matrix (Fin m) (Fin m) ℝ) y x - P y x = 0 at z
        change P y x = _
        rw [← sub_eq_zero.mp z]
        by_cases e : y = x
        · subst y; simp
        · simp [Matrix.one_apply, e, Pi.single_eq_of_ne e]
  have saturation {n : ℕ} (vals w b : Fin n → ℝ) (t : ℝ)
      (mass : ∑ x, b x = ∑ x, w x)
      (value : ∑ x, b x * vals x ≤ ∑ x, w x * vals x)
      (sign : ∀ x, 0 ≤ (b x - w x) * (vals x - t)) :
      ∀ x, vals x ≠ t → w x = b x := by
    have zero : ∑ x, (b x - w x) * (vals x - t) = 0 := by
      apply le_antisymm _ (Finset.sum_nonneg fun x _ => sign x)
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mass]
      linarith
    intro x hx
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sign x)).mp zero x (Finset.mem_univ _)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hx))).symm
  have maximize (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) (f g : X → Fin k → ℝ)
      (hf : IsGlobalMin (obsLaw p κ) (mixPairLaw p κ ε) f)
      (hc : IsCentered (obsLaw p κ) g) (hw : IsWhitened (obsLaw p κ) g) :
      topQuad p κ g ≤ topQuad p κ f := by
    have h := hf.2.2 g hc hw
    rw [expansion p hp hp1 κ hκ hX ε hε.le hε' f hf.1 hf.2.1,
        expansion p hp hp1 κ hκ hX ε hε.le hε' g hc hw] at h
    by_contra! hlt
    nlinarith [mul_pos hε (sub_pos.mpr hlt)]
  have dim (f : X → Fin k → ℝ) (hf : IsWhitened (obsLaw p κ) f) :
      Module.finrank ℝ (coordSpan f) = k := by
    let A := Matrix.of f
    let B : Matrix (Fin k) X ℝ := fun i x => obsLaw p κ x * f x i
    have hBA : B * A = 1 := by
      ext i j
      rw [Matrix.one_apply]
      exact hf i j
    change Module.finrank ℝ (Submodule.span ℝ (Set.range A.col)) = k
    rw [← Matrix.rank_eq_finrank_span_cols]
    have lo := Matrix.rank_mul_le_right B A
    rw [hBA, Matrix.rank_one, Fintype.card_fin] at lo
    exact le_antisymm (by simpa using A.rank_le_card_width) lo
  have eigAt (i : Fin (Fintype.card X)) : obsEig p κ i = vals i := by
    change (T.charpoly.roots.sort _).getD i 0 = _
    rw [sorted, List.getD_eq_getElem _ _ (by simpa using i.isLt)]
    simp [vals]
  have dimC : Module.finrank ℝ (centeredSpace (obsLaw p κ)) + 1 = Fintype.card X := by
    have hn : dotProductBilin ℝ ℝ (obsLaw p κ) ≠ 0 := by
      intro hz
      have h := LinearMap.congr_fun hz (fun _ => 1)
      change ∑ x, obsLaw p κ x * 1 = 0 at h
      simp [massX] at h
    unfold centeredSpace
    rw [← Module.finrank_pi ℝ (ι := X)]
    exact Module.Dual.finrank_ker_add_one_of_ne_zero hn
  let A (f : X → Fin k → ℝ) : Matrix (Fin (Fintype.card X)) (Fin k) ℝ :=
    fun i j => E (fun x => f x j) i
  let weight (f : X → Fin k → ℝ) (i : Fin (Fintype.card X)) := (A f * (A f)ᵀ) i i
  have wgram (f : X → Fin k → ℝ) (hf : IsWhitened (obsLaw p κ) f) : (A f)ᵀ * A f = 1 := by
    ext i j
    rw [Matrix.one_apply, ← hf i j]
    exact coordGram _ _
  have wquad (f : X → Fin k → ℝ) : topQuad p κ f = ∑ i, weight f i * vals i := by
    rw [quadExpansion]
    simp only [weight, Matrix.mul_apply, Matrix.transpose_apply, A, pow_two]
    rfl
  have mapSpan (f : X → Fin k → ℝ) :
      (coordSpan f).map E.toLinearMap = LinearMap.range (A f).mulVecLin := by
    rw [coordSpan, Submodule.map_span, Matrix.range_mulVecLin, ← Set.range_comp]
    rfl
  have classify (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1) (f : X → Fin k → ℝ)
      (hf : IsGlobalMin (obsLaw p κ) (mixPairLaw p κ ε) f) :
      (coordSpan f ≤ topSpace p κ k ∧ strictTopSpace p κ k ≤ coordSpan f) ∧
      ((k + 1 < Fintype.card X → obsEig p κ (k + 1) < obsEig p κ k) →
        coordSpan f = topSpace p κ k) := by
    have fc : coordSpan f ≤ centeredSpace (obsLaw p κ) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact hf.1 j
    have hdim := Submodule.finrank_mono fc
    rw [dim f hf.2.1] at hdim
    have kn : k < Fintype.card X := by omega
    let cut : Fin (Fintype.card X) := ⟨k, kn⟩
    have cutoff : obsEig p κ k = vals cut := eigAt cut
    let ix : Fin k ↪ Fin (Fintype.card X) :=
      ⟨fun j => ⟨j.val + 1, by omega⟩, fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    have nz (j : Fin k) : ix j ≠ j₀ := by intro h; have := congrArg Fin.val h; simp [ix, j₀] at this
    let g := fun x j => phi (ix j) x
    have hg := competitor ix nz
    have bcol (i j) : A g i j = if ix j = i then 1 else 0 := coordPhi _ _
    have b1 (j : Fin k) : weight g (ix j) = 1 := by
      simp [weight, Matrix.mul_apply, bcol, ix.injective.eq_iff]
    have b0 (i : Fin (Fintype.card X)) (hi : i ∉ Set.range ix) : weight g i = 0 := by
      have hh (j : Fin k) : ix j ≠ i := fun e => hi ⟨j, e⟩
      simp [weight, Matrix.mul_apply, bcol, hh]
    have rangeIx (i : Fin (Fintype.card X)) : i ∈ Set.range ix ↔ 0 < i.val ∧ i.val ≤ k := by
      constructor
      · rintro ⟨j, rfl⟩
        change 0 < j.val + 1 ∧ j.val + 1 ≤ k
        omega
      · intro h
        refine ⟨⟨i.val - 1, by omega⟩, Fin.ext ?_⟩
        change i.val - 1 + 1 = i.val
        omega
    have wz : weight f j₀ = 0 := by
      have h (j : Fin k) : A f j₀ j = 0 := (firstCoord _).trans (hf.1 j)
      simp [weight, Matrix.mul_apply, h]
    have wp := projectionWeights (A f) (wgram f hf.2.1)
    have bp := projectionWeights (A g) (wgram g hg.2)
    have mass : ∑ i, weight g i = ∑ i, weight f i := bp.1.trans wp.1.symm
    have optimal := maximize ε he he' f g hf hg.1 hg.2
    rw [wquad, wquad] at optimal
    have sign (i : Fin (Fintype.card X)) :
        0 ≤ (weight g i - weight f i) * (vals i - vals cut) := by
      by_cases iz : i = j₀
      · subst i
        rw [wz, b0 _ (by simpa [rangeIx, j₀]), sub_self, zero_mul]
      · have ip : 0 < i.val := Nat.pos_of_ne_zero fun e => iz (Fin.ext e)
        by_cases hi : i.val ≤ k
        · obtain ⟨j, hj⟩ := (rangeIx i).mpr ⟨ip, hi⟩
          rw [← hj, b1]
          exact mul_nonneg (sub_nonneg.mpr (wp.2 _).2.1)
            (sub_nonneg.mpr (psd.isHermitian.eigenvalues₀_antitone (show ix j ≤ cut from hj ▸ hi)))
        · rw [b0 i (fun h => hi ((rangeIx i).mp h).2), zero_sub]
          exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (wp.2 i).1)
            (sub_nonpos.mpr (psd.isHermitian.eigenvalues₀_antitone (show cut ≤ i from Nat.le_of_not_ge hi)))
    have sat := saturation vals (weight f) (weight g) (vals cut) mass optimal sign
    have low (i : Fin (Fintype.card X)) (hi : vals i < vals cut) : ∀ j, A f i j = 0 := by
      apply (wp.2 i).2.2.1
      change weight f i = 0
      rw [sat i hi.ne]
      apply b0
      intro h
      exact hi.not_ge (psd.isHermitian.eigenvalues₀_antitone (show i ≤ cut from ((rangeIx i).mp h).2))
    have upper : coordSpan f ≤ topSpace p κ k := by
      apply le_inf _ fc
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      apply (spectralMem (fun μ => obsEig p κ k ≤ μ) _).mpr
      intro i hi
      exact low i (by simpa [cutoff] using hi) j
    have inSpan (i : Fin (Fintype.card X)) (hi : weight f i = 1) : phi i ∈ coordSpan f := by
      have mem := (wp.2 i).2.2.2 hi
      rw [← mapSpan, ← Ephi] at mem
      obtain ⟨u, hu, eq⟩ := mem
      exact E.injective eq ▸ hu
    have lower : strictTopSpace p κ k ≤ coordSpan f := by
      intro u hu
      have hh := (spectralMem (fun μ => obsEig p κ k < μ) u).mp hu.1
      rw [← reconstruct u]
      apply Submodule.sum_mem
      intro i _
      by_cases iz : i = j₀
      · subst i
        have z : E u j₀ = 0 := (firstCoord u).trans hu.2
        simp [z]
      by_cases hi : vals cut < vals i
      · apply Submodule.smul_mem
        apply inSpan
        rw [sat i hi.ne']
        have ip : 0 < i.val := Nat.pos_of_ne_zero fun e => iz (Fin.ext e)
        have ik : i.val ≤ k := by
          by_contra! h
          exact hi.not_ge (psd.isHermitian.eigenvalues₀_antitone (show cut ≤ i from h.le))
        obtain ⟨j, rfl⟩ := (rangeIx i).mpr ⟨ip, ik⟩
        exact b1 j
      · rw [hh i (cutoff ▸ hi), zero_smul]
        exact Submodule.zero_mem _
    refine ⟨⟨upper, lower⟩, ?_⟩
    intro gap
    have bound : topSpace p κ k ≤ coordSpan g := by
      intro u hu
      have hh := (spectralMem (fun μ => obsEig p κ k ≤ μ) u).mp hu.1
      rw [← reconstruct u]
      apply Submodule.sum_mem
      intro i _
      by_cases iz : i = j₀
      · subst i
        have z : E u j₀ = 0 := (firstCoord u).trans hu.2
        simp [z]
      by_cases h : i ∈ Set.range ix
      · obtain ⟨j, rfl⟩ := h
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      · have ip : 0 < i.val := Nat.pos_of_ne_zero fun e => iz (Fin.ext e)
        have hi : k < i.val := lt_of_not_ge fun e => h ((rangeIx i).mpr ⟨ip, e⟩)
        let nextI : Fin (Fintype.card X) := ⟨k+1, by omega⟩
        have hn : vals nextI < obsEig p κ k := (eigAt nextI) ▸ gap nextI.isLt
        have lt := (psd.isHermitian.eigenvalues₀_antitone (show nextI ≤ i from hi)).trans_lt hn
        rw [hh i lt.not_ge, zero_smul]
        exact Submodule.zero_mem _
    apply Submodule.eq_of_le_of_finrank_eq upper
    have h := Submodule.finrank_mono bound
    rw [dim g hg.2] at h
    exact le_antisymm (Submodule.finrank_mono upper) (by rwa [dim f hf.2.1])
  have count : T.rank = Fintype.card {x // psd.isHermitian.eigenvalues x ≠ 0} := by
    rw [← psd.isHermitian.rank_eq_card_non_zero_eigs]
    have back : I * (F * Fᵀ) * D = T := by
      rw [← similar, Matrix.mul_assoc I _ D, Matrix.mul_assoc (D * T) I D, invD, Matrix.mul_one,
        ← Matrix.mul_assoc, invD, Matrix.one_mul]
    have shrink (A B C : Matrix X X ℝ) : (A * B * C).rank ≤ B.rank :=
      (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    exact le_antisymm (back ▸ shrink I (F * Fᵀ) D) (similar ▸ shrink D T I)
  let indexEquiv : Fin (Fintype.card X) ≃ X := Fintype.equivOfCardEq (Fintype.card_fin _)
  have eig (i : Fin (Fintype.card X)) :
      obsEig p κ i = psd.isHermitian.eigenvalues₀ i := by
    change (T.charpoly.roots.sort _).getD i 0 = _
    rw [sorted, List.getD_eq_getElem _ _ (by simpa using i.isLt)]
    simp
  have endEig (i : ℕ) (hi : Fintype.card X ≤ i) : obsEig p κ i = 0 := by
    change (T.charpoly.roots.sort _).getD i 0 = _
    rw [sorted]
    apply List.getD_eq_default
    simpa using hi
  have ee (i : Fin (Fintype.card X)) :
      psd.isHermitian.eigenvalues (indexEquiv i) = psd.isHermitian.eigenvalues₀ i := by
    change psd.isHermitian.eigenvalues₀ (indexEquiv.symm (indexEquiv i)) = _
    rw [indexEquiv.symm_apply_apply]
  have enon (i : ℕ) : 0 ≤ obsEig p κ i := by
    by_cases hi : i < Fintype.card X
    · let j : Fin (Fintype.card X) := ⟨i, hi⟩
      change 0 ≤ obsEig p κ j
      rw [eig, ← ee]
      exact psd.eigenvalues_nonneg _
    · rw [endEig _ (by omega)]
  have small (hr : obsRank p κ < k) (i : ℕ) (hpos : 0 < obsEig p κ i) : i < k := by
    by_cases hi : i < Fintype.card X
    · let j : Fin (Fintype.card X) := ⟨i, hi⟩
      let lift (l : Fin (i+1)) : Fin (Fintype.card X) :=
        ⟨l.val, lt_of_le_of_lt (Nat.le_of_lt_succ l.isLt) hi⟩
      have emb (l : Fin (i+1)) :
          psd.isHermitian.eigenvalues (indexEquiv (lift l)) ≠ 0 := by
        rw [ee]
        apply ne_of_gt
        apply lt_of_lt_of_le (b := psd.isHermitian.eigenvalues₀ j)
        · rwa [← eig]
        · exact psd.isHermitian.eigenvalues₀_antitone (show l.val ≤ i by have := l.isLt; omega)
      let g (l : Fin (i+1)) : {x // psd.isHermitian.eigenvalues x ≠ 0} := ⟨_, emb l⟩
      have inj : Function.Injective g := by
        intro a b h
        have hh := indexEquiv.injective (congrArg Subtype.val h)
        exact Fin.ext (congrArg (fun t : Fin (Fintype.card X) => t.val) hh)
      have hcard := Fintype.card_le_of_injective g inj
      rw [← count, Fintype.card_fin] at hcard
      change T.rank - 1 < k at hr
      omega
    · rw [endEig _ (by omega)] at hpos
      exact False.elim (lt_irrefl _ hpos)
  have splitSpan (P K V : Submodule ℝ (X → ℝ)) (hPK : Disjoint P K)
      (hP : P ≤ V) (hV : V ≤ P ⊔ K) :
      ∃ W : Submodule ℝ (X → ℝ), W ≤ K ∧
        Module.finrank ℝ W = Module.finrank ℝ V - Module.finrank ℝ P ∧ V = P ⊔ W := by
    let W := K ⊓ V
    have eqV : V = P ⊔ W := by
      simpa only [inf_eq_right.mpr hV] using sup_inf_assoc_of_le K hP
    have d : Disjoint P W := hPK.mono_right inf_le_left
    have h := Submodule.finrank_sup_add_finrank_inf_eq P W
    rw [← eqV, d.eq_bot, finrank_bot, add_zero] at h
    exact ⟨W, inf_le_left, by omega, eqV⟩
  have realize (V : Submodule ℝ (X → ℝ)) (hV : V ≤ centeredSpace (obsLaw p κ))
      (hd : Module.finrank ℝ V = k) : ∃ h : X → Fin k → ℝ,
      IsCentered (obsLaw p κ) h ∧ IsWhitened (obsLaw p κ) h ∧ coordSpan h = V := by
    let L : V →ₗ[ℝ] EuclideanSpace ℝ X :=
      { toFun := fun v => WithLp.toLp 2 (fun z => Real.sqrt ((obsLaw p κ) z) * v.val z)
        map_add' := fun v w => by ext z; simp [mul_add]
        map_smul' := fun c v => by ext z; simp [mul_left_comm] }
    have inj : Function.Injective L := by
      intro v w h
      apply Subtype.ext
      funext z
      exact mul_left_cancel₀ (Real.sqrt_pos.mpr (hX z)).ne'
        (congrArg (fun a : EuclideanSpace ℝ X => a z) h)
    let E := LinearEquiv.ofInjective L inj
    have hd' : Module.finrank ℝ (LinearMap.range L) = k := E.finrank_eq.symm.trans hd
    let b := (stdOrthonormalBasis ℝ (LinearMap.range L)).reindex (finCongr hd')
    let c := b.toBasis.map E.symm
    let h : X → Fin k → ℝ := fun z i => (c i).val z
    have hc : IsCentered (obsLaw p κ) h := fun i => hV (c i).property
    have hw : IsWhitened (obsLaw p κ) h := by
      intro i j
      have eval (a : Fin k) (z : X) : (b a).val z = Real.sqrt ((obsLaw p κ) z) * h z a := by
        change (b a).val z = (E (E.symm (b a))).val z
        rw [E.apply_symm_apply]
      rw [← b.inner_eq_ite i j, Submodule.coe_inner, PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro z _
      simp only [Real.inner_apply, eval]
      have hs := Real.sq_sqrt (hX z).le
      calc
        _ = Real.sqrt ((obsLaw p κ) z) ^ 2 * h z i * h z j := by rw [hs]
        _ = _ := by ring
    refine ⟨h, hc, hw, ?_⟩
    apply (Submodule.span_range_subtype_eq_top_iff V (fun i => (c i).property)).mp
    exact c.span_eq

  let P := posSpace p κ
  let K := obsKerSpace p κ
  let C := centeredSpace (obsLaw p κ)
  have ccoord (v : X → ℝ) : v ∈ C ↔ E v j₀ = 0 := by
    change (∑ x, obsLaw p κ x * v x) = 0 ↔ coords v j₀ = 0
    rw [firstCoord]
  have kernelCoord (v : X → ℝ) : v ∈ LinearMap.ker T.toLin' ↔ ∀ i, vals i * E v i = 0 := by
    change T *ᵥ v = 0 ↔ _
    constructor
    · intro h i
      change vals i * coords v i = 0
      rw [← coordEig, h]
      exact congrFun (map_zero E) i
    · intro h
      apply E.injective
      rw [map_zero]
      funext i
      exact (coordEig v i).trans (h i)
  have kerK : K = LinearMap.ker T.toLin' := by
    apply inf_eq_left.mpr
    intro v hv
    apply (ccoord v).mpr
    simpa only [firstVal, one_mul] using (kernelCoord v).mp hv j₀
  have disj : Disjoint P K := by
    apply Submodule.disjoint_def.mpr
    intro v hv hkv
    rw [kerK] at hkv
    apply E.injective
    rw [map_zero]
    funext i
    by_cases h : 0 < vals i
    · exact (mul_eq_zero.mp ((kernelCoord v).mp hkv i)).resolve_left h.ne'
    · exact (spectralMem (fun μ => 0 < μ) v).mp hv.1 i h
  have posPhi (i : Fin (Fintype.card X)) (hn : i ≠ j₀) (hi : 0 < vals i) : phi i ∈ P := by
    constructor
    · apply (spectralMem (fun μ => 0 < μ) _).mpr
      intro j hj
      change coords (phi i) j = 0
      rw [coordPhi, if_neg (fun (e : i = j) => hj (e ▸ hi))]
    · exact (ccoord _).mpr ((coordPhi i j₀).trans (if_neg hn))
  have decomp : P ⊔ K = C := by
    apply le_antisymm (sup_le inf_le_right inf_le_right)
    intro v hv
    rw [← reconstruct v]
    apply Submodule.sum_mem
    intro i _
    by_cases hz : i = j₀
    · subst i
      simp [(ccoord v).mp hv]
    apply Submodule.smul_mem
    by_cases hi : 0 < vals i
    · exact (le_sup_left : P ≤ P ⊔ K) (posPhi i hz hi)
    · apply (le_sup_right : K ≤ P ⊔ K)
      rw [kerK, kernelCoord]
      intro j
      change vals j * coords (phi i) j = 0
      rw [coordPhi]
      split_ifs with h
      · subst j
        have nn : 0 ≤ vals i := (eigAt i) ▸ enon i
        simp [le_antisymm (le_of_not_gt hi) nn]
      · simp
  have pdim : Module.finrank ℝ P = obsRank p κ := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq P K
    rw [decomp, disj.eq_bot, finrank_bot, add_zero, kerK] at h
    have q := T.toLin'.finrank_range_add_finrank_ker
    rw [Module.finrank_pi] at q
    change T.rank + Module.finrank ℝ (LinearMap.ker T.toLin') = Fintype.card X at q
    change Module.finrank ℝ C + 1 = Fintype.card X at dimC
    change _ = T.rank - 1
    omega
  refine ⟨?_, fun f hc hw => ?_⟩
  · intro hr ε hε hε'
    constructor
    · symm
      apply Finset.sum_subset_zero_on_sdiff
      · intro i hi
        obtain ⟨hI, hpI⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, (small hr i hpI).le⟩
      · intro i hi
        obtain ⟨hik, hn⟩ := Finset.mem_sdiff.mp hi
        by_contra hne
        have pos := lt_of_le_of_ne (enon i) (Ne.symm hne)
        have hlt : i < Fintype.card X := by
          by_contra! hc
          exact hne (endEig i hc)
        exact hn (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hik).1, by omega⟩, pos⟩)
      · intros; rfl

    · constructor
      · intro f hf
        have cutoff : obsEig p κ k = 0 := by
          apply le_antisymm _ (enon k)
          exact le_of_not_gt (fun h => (Nat.lt_irrefl k) (small hr k h))
        have low := (classify ε hε hε' f hf).1.2
        unfold strictTopSpace at low
        rw [cutoff] at low
        change P ≤ coordSpan f at low
        have fc : coordSpan f ≤ C := by
          apply Submodule.span_le.mpr
          rintro _ ⟨j, rfl⟩
          exact hf.1 j
        obtain ⟨W, hW, hd, hs⟩ := splitSpan P K _ disj low (decomp ▸ fc)
        exact ⟨low, W, hW, by rwa [dim f hf.2.1, pdim] at hd, hs⟩
      · intro W hW hd
        have dw := disj.mono_right hW
        have dd := Submodule.finrank_sup_add_finrank_inf_eq P W
        rw [dw.eq_bot, finrank_bot, add_zero, pdim, hd] at dd
        obtain ⟨f, hc, hw, spanF⟩ := realize (P ⊔ W)
          ((sup_le_sup_left hW P).trans decomp.le) (by omega)
        refine ⟨f, ⟨hc, hw, ?_⟩, spanF⟩
        intro g gc gw
        have wg := projectionWeights (A g) (wgram g gw)
        have covers (i : Fin (Fintype.card X)) (hn : i ≠ j₀) (hi : 0 < vals i) : weight f i = 1 := by
          have mem : phi i ∈ coordSpan f := spanF ▸ (le_sup_left : P ≤ P ⊔ W) (posPhi i hn hi)
          have m : E (phi i) ∈ (coordSpan f).map E.toLinearMap := ⟨_, mem, rfl⟩
          rw [mapSpan, Ephi] at m
          obtain ⟨v, hv⟩ := m
          change A f *ᵥ v = Pi.single i 1 at hv
          have eq : (A f * (A f)ᵀ) *ᵥ Pi.single i 1 = Pi.single i 1 := by
            rw [← hv, Matrix.mulVec_mulVec, Matrix.mul_assoc, wgram f hw, Matrix.mul_one]
          simpa [Matrix.mulVec_single_one, weight] using congrFun eq i
        have valBound : topQuad p κ g ≤ topQuad p κ f := by
          rw [wquad, wquad]
          apply Finset.sum_le_sum
          intro i _
          by_cases hz : i = j₀
          · subst i
            have zeroW (u : X → Fin k → ℝ) (hc' : IsCentered (obsLaw p κ) u) : weight u j₀ = 0 := by
              have h (j : Fin k) : A u j₀ j = 0 := (firstCoord _).trans (hc' j)
              simp [weight, Matrix.mul_apply, h]
            rw [zeroW g gc, zeroW f hc]
          · have nn : 0 ≤ vals i := (eigAt i) ▸ enon i
            rcases nn.eq_or_lt with eq | pos
            · simp [← eq]
            · rw [covers i hz pos]
              exact mul_le_mul_of_nonneg_right (wg.2 i).2.1 nn
        rw [expansion p hp hp1 κ hκ hX ε hε.le hε' f hc hw,
          expansion p hp hp1 κ hκ hX ε hε.le hε' g gc gw]
        exact sub_le_sub_left (mul_le_mul_of_nonneg_left valBound (by positivity)) _
  · simpa using expansion p hp hp1 κ hκ hX 0 (by norm_num) (by norm_num) f hc hw

end SameStatePairs
