-- Prove2me | solution 1 for EulerSparsify.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T16:16:44.275809+00:00
-- url     : https://prove2.me/submissions/de424cff-b425-4529-b12d-0fbfdb8ae71e

import Definitions.hex_28.hex_f8.Def_EulerSparsify_IsNestedER
import Definitions.hex_13.hex_8f.Def_EulerSparsify_Qmat

open scoped InnerProductSpace

namespace EulerSparsify

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

private theorem lin_mul {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq κ] [DecidableEq ν] (A : Matrix ι κ ℝ) (B : Matrix κ ν ℝ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  ext1 x
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private theorem lin_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℝ) :
    A.transpose.toEuclideanLin = A.toEuclideanLin.adjoint := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint A

private theorem lin_single {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (j : κ) (i : ι) :
    A.toEuclideanLin (EuclideanSpace.single j 1) i = A i j := by
  simp [EuclideanSpace.single]

private theorem circ_iff (G : DiGraph V E) (S : Finset E) (x : EuclideanSpace ℝ E) :
    x ∈ G.circ S ↔ G.incMat.transpose.toEuclideanLin x = 0 ∧ ∀ e ∉ S, x e = 0 := by
  simp [DiGraph.circ, EuclideanSpace.proj]

private theorem circ_mono (G : DiGraph V E) {S T : Finset E} (h : S ⊆ T) :
    G.circ S ≤ G.circ T := by
  intro x hx
  obtain ⟨hker, hsupp⟩ := (circ_iff G S x).1 hx
  exact (circ_iff G T x).2 ⟨hker, fun e he => hsupp e (fun hs => he (h hs))⟩

private theorem circ_ortho (G : DiGraph V E) {S T : Finset E} (h : Disjoint S T) :
    G.circ T ≤ (G.circ S)ᗮ := by
  intro x hx
  rw [Submodule.mem_orthogonal']
  intro y hy
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  apply Finset.sum_eq_zero
  intro e _
  change y e * star (x e) = 0
  by_cases he : e ∈ S
  · rw [((circ_iff G T x).1 hx).2 e (fun ht => Finset.disjoint_left.mp h he ht)]
    simp
  · rw [((circ_iff G S y).1 hy).2 e he]
    simp

private theorem qlin (G : DiGraph V E) (P : NestedFamily V E) (i : Fin P.I)
    (x : EuclideanSpace ℝ E) :
    (Qmat G P i).toEuclideanLin x =
      (G.circ (P.Ed i)).starProjection x - (G.circ (P.Ed i \ P.F i)).starProjection x := by
  simp [Qmat, projMat]

private theorem qmem (G : DiGraph V E) (P : NestedFamily V E) (i : Fin P.I)
    (x : EuclideanSpace ℝ E) : (Qmat G P i).toEuclideanLin x ∈ G.circ (P.Ed i) := by
  rw [qlin]
  exact (G.circ (P.Ed i)).sub_mem (Submodule.starProjection_apply_mem _ _)
    (circ_mono G Finset.sdiff_subset (Submodule.starProjection_apply_mem _ _))

private theorem qsymm (G : DiGraph V E) (P : NestedFamily V E) (i : Fin P.I) :
    (Qmat G P i).transpose = Qmat G P i := by
  have hs (S : Submodule ℝ (EuclideanSpace ℝ E)) : (projMat S).transpose = projMat S := by
    apply Matrix.toEuclideanLin.injective
    rw [lin_transpose]
    simp only [projMat, LinearEquiv.apply_symm_apply, LinearMap.IsSymmetric.adjoint_eq
      S.starProjection_isSymmetric]
  simp [Qmat, Matrix.transpose_sub, hs]

private theorem qidem (G : DiGraph V E) (P : NestedFamily V E) (i : Fin P.I) :
    Qmat G P i * Qmat G P i = Qmat G P i := by
  apply Matrix.toEuclideanLin.injective
  rw [lin_mul]
  ext1 x
  change (Qmat G P i).toEuclideanLin ((Qmat G P i).toEuclideanLin x) = _
  conv_lhs => rw [qlin]
  rw [Submodule.starProjection_eq_self_iff.mpr (qmem G P i x)]
  suffices hz : (G.circ (P.Ed i \ P.F i)).starProjection ((Qmat G P i).toEuclideanLin x) = 0 by
    rw [hz, sub_zero]
  rw [qlin, map_sub, sub_eq_zero]
  exact DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le
    (circ_mono G (Finset.sdiff_subset : P.Ed i \ P.F i ⊆ P.Ed i))) x |>.trans
      (Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)).symm

private theorem qmul_zero (G : DiGraph V E) (P : NestedFamily V E) (i j : Fin P.I)
    (h : Disjoint (P.Ed i) (P.Ed j) ∨ P.Ed j ⊆ P.Ed i \ P.F i) :
    Qmat G P i * Qmat G P j = 0 := by
  apply Matrix.toEuclideanLin.injective
  rw [lin_mul, map_zero]
  ext1 x
  change (Qmat G P i).toEuclideanLin ((Qmat G P j).toEuclideanLin x) = 0
  rw [qlin]
  rcases h with hd | hs
  · have ha := circ_ortho G hd (qmem G P j x)
    have hb := Submodule.orthogonal_le (circ_mono G
      (Finset.sdiff_subset : P.Ed i \ P.F i ⊆ P.Ed i)) ha
    have hza := (Submodule.starProjection_apply_eq_zero_iff (K := G.circ (P.Ed i))).2 ha
    have hzb := (Submodule.starProjection_apply_eq_zero_iff (K := G.circ (P.Ed i \ P.F i))).2 hb
    rw [hza, hzb, sub_zero]
  · have hb := circ_mono G hs (qmem G P j x)
    have ha := circ_mono G Finset.sdiff_subset hb
    rw [Submodule.starProjection_eq_self_iff.mpr ha, Submodule.starProjection_eq_self_iff.mpr hb,
      sub_self]

private theorem pinv_solves {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] (L : X →ₗ[ℝ] X) {b : X} (hb : b ∈ LinearMap.range L) :
    L (HarmonicGames.Decomposition.pinv L b) = b := by
  let K := LinearMap.ker L
  let R := LinearMap.range (L ∘ₗ Kᗮ.subtype)
  have hR : b ∈ R := by
    obtain ⟨x, rfl⟩ := hb
    refine ⟨⟨x - K.starProjection x, K.sub_starProjection_mem_orthogonal x⟩, ?_⟩
    change L (x - K.starProjection x) = L x
    have hz : L (K.starProjection x) = 0 := Submodule.starProjection_apply_mem K x
    rw [map_sub, hz, sub_zero]
  unfold HarmonicGames.Decomposition.pinv
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply]
  change ((LinearEquiv.ofInjective (L ∘ₗ Kᗮ.subtype)
    (HarmonicGames.Decomposition.pinv_restrict_injective L))
    ((LinearEquiv.ofInjective (L ∘ₗ Kᗮ.subtype)
      (HarmonicGames.Decomposition.pinv_restrict_injective L)).symm
      (R.orthogonalProjectionOnto b)) : X) = b
  rw [LinearEquiv.apply_symm_apply]
  exact Submodule.starProjection_eq_self_iff.mpr hR

private theorem proj_diag (G : DiGraph V E) (S : Finset E) (f : E) (hf : f ∈ S) :
    projMat (G.circ S) f f = 1 - (G.unitOn S).effRes (G.head f) (G.tail f) := by
  let D := (G.unitOn S).wMat
  let B := G.incMat
  let A := (B.transpose * D).toEuclideanLin
  let L := (G.unitOn S).lap.toEuclideanLin
  let ef : EuclideanSpace ℝ E := EuclideanSpace.single f 1
  have hD (x : EuclideanSpace ℝ E) (e : E) : D.toEuclideanLin x e =
      (if e ∈ S then 1 else 0) * x e := by
    change (D.mulVec x.ofLp) e = _
    simp [D, DiGraph.wMat, DiGraph.unitOn, DiGraph.withWeights, Matrix.mulVec_diagonal]
  have hDfix (x : EuclideanSpace ℝ E) (hx : ∀ e ∉ S, x e = 0) : D.toEuclideanLin x = x := by
    ext e
    rw [hD]
    by_cases he : e ∈ S
    · simp [he]
    · simp [he, hx e he]
  have hAt : A.adjoint = (D * B).toEuclideanLin := by
    rw [← lin_transpose]
    simp [Matrix.transpose_mul, D, DiGraph.wMat]
  have hL : L = A ∘ₗ A.adjoint := by
    have hDD : D * D = D := by
      simp only [D, DiGraph.wMat, Matrix.diagonal_mul_diagonal]
      congr 1
      funext e
      by_cases he : e ∈ S <;> simp [DiGraph.unitOn, DiGraph.withWeights, he]
    rw [hAt, ← lin_mul, ← Matrix.mul_assoc, Matrix.mul_assoc B.transpose D D, hDD]
    rfl
  have hef (e : E) (he : e ∉ S) : ef e = 0 := by
    have hne : e ≠ f := fun h => he (h ▸ hf)
    simp [ef, hne]
  have hAef : A ef = B.transpose.toEuclideanLin ef := by
    change (B.transpose * D).toEuclideanLin ef = _
    rw [lin_mul, LinearMap.comp_apply, hDfix ef hef]
  have hAx (x : EuclideanSpace ℝ E) (hx : x ∈ G.circ S) : A x = 0 := by
    obtain ⟨hker, hsupp⟩ := (circ_iff G S x).1 hx
    change (B.transpose * D).toEuclideanLin x = _
    rw [lin_mul, LinearMap.comp_apply, hDfix x hsupp]
    exact hker
  let z := HarmonicGames.Decomposition.pinv L (A ef)
  let y := A.adjoint z
  have hz : L z = A ef := pinv_solves L (by
    rw [hL, LinearMap.range_self_comp_adjoint]
    exact LinearMap.mem_range_self A ef)
  have hy (e : E) (he : e ∉ S) : y e = 0 := by
    change A.adjoint z e = 0
    rw [hAt, lin_mul, LinearMap.comp_apply, hD]
    simp [he]
  have hAy : A y = A ef := by simpa [hL, y] using hz
  have hproj : (G.circ S).starProjection ef = ef - y := by
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · apply (circ_iff G S _).2
      refine ⟨?_, fun e he => by simp [hef e he, hy e he]⟩
      have hDy := hDfix y hy
      change B.transpose.toEuclideanLin (ef - y) = 0
      rw [map_sub, sub_eq_zero, ← hAef, ← hAy]
      change (B.transpose * D).toEuclideanLin y = _
      rw [lin_mul, LinearMap.comp_apply, hDy]
    · rw [sub_sub_cancel, Submodule.mem_orthogonal']
      intro x hx
      change ⟪A.adjoint z, x⟫_ℝ = 0
      rw [LinearMap.adjoint_inner_left, hAx x hx, inner_zero_right]
  have hBy (v : V) : A ef v = (Pi.single (G.head f) 1 - Pi.single (G.tail f) 1 : V → ℝ) v := by
    rw [hAef, lin_single]
    simp [B, DiGraph.incMat, DiGraph.Hmat, DiGraph.Tmat, Pi.single_apply, eq_comm]
  have hres : (G.unitOn S).effRes (G.head f) (G.tail f) = ⟪A ef, z⟫_ℝ := by
    have hb : (A ef).ofLp = (Pi.single (G.head f) 1 - Pi.single (G.tail f) 1 : V → ℝ) := funext hBy
    have hz' : z.ofLp = (pinvMat (G.unitOn S).lap).mulVec (A ef).ofLp := by
      change _ = ((pinvMat (G.unitOn S).lap).toEuclideanLin (A ef)).ofLp
      simp [pinvMat, z, L]
    rw [DiGraph.effRes, ← hb, ← hz', EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  rw [← lin_single (projMat (G.circ S)) f f, projMat, LinearEquiv.apply_symm_apply]
  change (G.circ S).starProjection ef f = _
  rw [hproj, hres]
  have hyf : y f = ⟪A ef, z⟫_ℝ := by
    rw [← LinearMap.adjoint_inner_right]
    simp [ef, y, EuclideanSpace.inner_single_left]
  change ef f - y f = _
  simp [ef, hyf]

end EulerSparsify

open EulerSparsify

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem solution (G : DiGraph V E) (hw : ∀ e, 0 < G.w e) (ρ : ℝ) (P : NestedFamily V E)
    (hP : IsNestedER G ρ P) :
    (∀ i, (Qmat G P i).transpose = Qmat G P i ∧ Qmat G P i * Qmat G P i = Qmat G P i) ∧
    (∀ i (x : EuclideanSpace ℝ E), Matrix.toEuclideanLin (Qmat G P i) x ∈ G.circ (P.Ed i)) ∧
    (∀ i i', i ≠ i' → Qmat G P i * Qmat G P i' = 0) ∧
    (∀ i, ∀ f ∈ P.F i, 1 - ρ ≤ Qmat G P i f f) := by
  obtain ⟨hsub, hF, _, _, hdiam, hlevel, hlow, hhigh, hnest⟩ := hP
  refine ⟨fun i => ⟨qsymm G P i, qidem G P i⟩, qmem G P, ?_, ?_⟩
  · have hordered (i j : Fin P.I) (h : P.j i < P.j j) : Qmat G P i * Qmat G P j = 0 := by
      by_cases hd : Disjoint (P.Ed i) (P.Ed j)
      · exact qmul_zero G P i j (Or.inl hd)
      have hn : (Finset.univ : Finset E).Nonempty := by
        by_contra! hz
        apply hd
        exact Finset.disjoint_left.mpr fun e _ _ =>
          Finset.notMem_empty e (hz ▸ Finset.mem_univ e)
      have hp : 0 < G.wmin := by
        rw [DiGraph.wmin, dif_pos hn, Finset.lt_inf'_iff]
        exact fun e _ => hw e
      have hlt : P.b G i < P.b G j :=
        mul_lt_mul_of_pos_right (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) h) hp
      have hgap : 2 * P.b G i ≤ P.b G j := by
        have hpow : (2 : ℝ) ^ (P.j i + 1) ≤ 2 ^ P.j j :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)] at hpow
        simpa [NestedFamily.b, mul_left_comm, mul_comm, mul_assoc] using
          mul_le_mul_of_nonneg_right hpow hp.le
      have hji := (hnest i j hlt).resolve_left hd
      apply qmul_zero G P i j (Or.inr ?_)
      intro e he
      refine Finset.mem_sdiff.mpr ⟨hji he, fun hfe => ?_⟩
      exact (not_lt_of_ge (hgap.trans (hlow j e he))) (hhigh i e hfe)
    intro i j hij
    rcases lt_trichotomy (P.j i) (P.j j) with h | h | h
    · exact hordered i j h
    · apply qmul_zero G P i j (Or.inl ?_)
      apply Finset.disjoint_left.mpr
      intro e ei ej
      exact Finset.disjoint_left.mp (hlevel i j hij h)
        (Finset.mem_filter.mp (hsub i ei)).2.1 (Finset.mem_filter.mp (hsub j ej)).2.1
    · simpa [Matrix.transpose_mul, qsymm] using congrArg Matrix.transpose (hordered j i h)
  · intro i f hf
    let ef : EuclideanSpace ℝ E := EuclideanSpace.single f 1
    have hzero : (G.circ (P.Ed i \ P.F i)).starProjection ef = 0 := by
      apply (Submodule.starProjection_apply_eq_zero_iff (K := G.circ (P.Ed i \ P.F i))).2
      rw [Submodule.mem_orthogonal']
      intro x hx
      have hfx := ((circ_iff G _ x).1 hx).2 f (by simp [hf])
      simp [ef, EuclideanSpace.inner_single_left, hfx]
    have hdiag : Qmat G P i f f = projMat (G.circ (P.Ed i)) f f := by
      rw [← lin_single (Qmat G P i) f f, ← lin_single (projMat (G.circ (P.Ed i))) f f, qlin]
      change ((G.circ (P.Ed i)).starProjection ef -
        (G.circ (P.Ed i \ P.F i)).starProjection ef) f = _
      rw [hzero, sub_zero]
      simp [projMat, ef]
    have hf' := hF i hf
    have hends := (Finset.mem_filter.mp (hsub i hf')).2
    rw [hdiag, proj_diag G (P.Ed i) f hf']
    exact sub_le_sub_left ((hdiam i).2 _ hends.1 _ hends.2) 1
