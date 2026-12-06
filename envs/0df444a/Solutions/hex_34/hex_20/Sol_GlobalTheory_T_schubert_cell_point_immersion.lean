-- Prove2me | solution 1 for GlobalTheory.T.schubert_cell_point_immersion
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:38:17.398588+00:00
-- url     : https://prove2.me/submissions/96ab074a-e419-46ae-bf06-dbc05c5c3846

import Mathlib
import Definitions.hex_2f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellPointImmersion
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_55.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellPointImmersionStatement
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_33.hex_e8.Thm_GlobalTheory_FlagZ_det_lowMat_lead
import Theorems.hex_31.hex_dd.Thm_GlobalTheory_FlagZ_exists_det_eq_sign_mul_minor
import Theorems.hex_c4.hex_f2.Thm_GlobalTheory_FlagZ_isImmersion_of_X_mem_range
import Theorems.hex_b1.hex_8b.Thm_GlobalTheory_ProjFrac_awayToSection_mk
import Theorems.hex_64.hex_cf.Thm_GlobalTheory_ProjPoint_awayLift_mk_mul
import Theorems.hex_57.hex_15.Thm_GlobalTheory_ProjPoint_ofHom_preimage_basicOpen
import Theorems.hex_08.hex_25.Thm_GlobalTheory_ProjSpace_isAffineOpen_chart
import Theorems.hex_b2.hex_ff.Thm_GlobalTheory_ProjSpace_mem_spOpen
import Theorems.hex_ee.hex_48.Thm_GlobalTheory_ProjSpace_pullRatio_of_eq
import Theorems.hex_45.hex_f5.Thm_GlobalTheory_det_submatrix_mul_eq_sum_minors
import Theorems.hex_d5.hex_79.Thm_P2M_GlobalTheory_ProjPoint_ofHom_eq_away__d7d4db5ef24f
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory.ProjSpace
namespace GlobalTheory.FlagZ
variable {N : ℕ} {A : Type} [CommRing A]
theorem det_updateRow_of_col_eq {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n A) (hM : M.det = 1) (j : n)
    (hj : ∀ c, M c j = (1 : Matrix n n A) c j) (r : n → A) : (M.updateRow j r).det = r j := by
  have h := congrFun (mulVec_cramer Mᵀ r) j
  rw [det_transpose, hM, one_smul] at h
  rw [← h, ← cramer_transpose_apply]
  simp [mulVec, dotProduct, hj, one_apply]
end GlobalTheory.FlagZ
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic
namespace GlobalTheory.FlagZ
section Minor
variable {N : ℕ} {A B : Type} [CommRing A] [CommRing B]
end Minor
end GlobalTheory.FlagZ
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory.ProjSpace
namespace GlobalTheory.FlagZ
variable {N : ℕ} {A : Type} [CommRing A]
variable {ι κ : Type} (a : κ → ι) (l : κ → Fin (N + 1))
theorem exists_det_lowMat_eq (w : ι → Equiv.Perm (Fin N)) (τ : ι) (m : Fin (N + 1)) (e : Fin m → Fin N)
    (he : Function.Injective e) : ∃ (c : Fin (plDim N m + 1)) (ε : ℤˣ),
      ((lowMat a l τ).submatrix e (Fin.castLE m.is_le)).det =
        ((ε : ℤ) : CellRing a l) * plVec (cellGL a l w τ).1 m c := by
  obtain ⟨I, ε, h⟩ := exists_det_eq_sign_mul_minor (cellGL a l w τ).1 m ((w τ).symm ∘ e)
    ((w τ).symm.injective.comp he)
  refine ⟨rowsEquiv N m I, ε, ?_⟩
  rw [plVec_rowsEquiv, ← h]
  congr 1
  refine Matrix.ext fun i j => ?_
  change _ = lowMat a l τ (w τ ((w τ).symm (e i))) _
  rw [Equiv.apply_symm_apply]
  rfl
end GlobalTheory.FlagZ
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory.ProjSpace
namespace GlobalTheory.FlagZ
variable {N : ℕ} {A : Type} [CommRing A]
variable {ι κ : Type} (a : κ → ι) (l : κ → Fin (N + 1))
theorem exists_X_eq_plVec [Finite κ] (w : ι → Equiv.Perm (Fin N)) (x : CellVar a l) :
    ∃ (k : κ) (c : Fin (plDim N (l k) + 1)) (ε : ℤˣ),
      MvPolynomial.X x = ((ε : ℤ) : CellRing a l) * plVec (cellGL a l w (a k)).1 (l k) c := by
  obtain ⟨⟨τ, i, j⟩, k₀, hk₀, h₁, h₂⟩ := x
  obtain ⟨k, ⟨rfl, hj⟩, hmin⟩ := Set.exists_min_image {k | a k = τ ∧ (j : ℕ) < l k} (fun k => (l k : ℕ))
    (Set.toFinite _) ⟨k₀, hk₀, h₁⟩
  have hi : (l k : ℕ) ≤ i := (hmin k₀ ⟨hk₀, h₁⟩).trans h₂
  have hinj : Function.Injective (Function.update (Fin.castLE (l k).is_le) ⟨j, hj⟩ i) := by
    intro s t hst
    by_cases hs : s = ⟨j, hj⟩ <;> by_cases ht : t = ⟨j, hj⟩
    · rw [hs, ht]
    · rw [hs, Function.update_self, Function.update_of_ne ht] at hst
      exact absurd (hi.trans_eq (congrArg Fin.val hst)) t.2.not_ge
    · rw [ht, Function.update_self, Function.update_of_ne hs] at hst
      exact absurd (hi.trans_eq (congrArg Fin.val hst.symm)) s.2.not_ge
    · rw [Function.update_of_ne hs, Function.update_of_ne ht] at hst
      exact Fin.castLE_injective _ hst
  obtain ⟨c, ε, h⟩ := exists_det_lowMat_eq a l w (a k) (l k) _ hinj
  refine ⟨k, c, ε, Eq.trans ?_ h⟩
  have hd := det_updateRow_of_col_eq _ (det_lowMat_lead a l (a k) (l k)) ⟨j, hj⟩ (fun c => by
    refine (dif_neg fun ⟨k', hk', h₃, h₄⟩ => ((hmin k' ⟨hk', h₃⟩).trans h₄).not_gt c.2).trans ?_
    simp only [one_apply, (Fin.castLE_injective _).eq_iff]) fun c => lowMat a l (a k) i (Fin.castLE (l k).is_le c)
  refine Eq.trans (Eq.trans ?_ hd.symm) ?_
  · change _ = lowMat a l (a k) i j
    rw [lowMat, of_apply, dif_pos ⟨k₀, hk₀, h₁, h₂⟩]
  · congr 1
    refine Matrix.ext fun s t => ?_
    by_cases hs : s = ⟨j, hj⟩
    · simp [hs]
    · simp [updateRow_ne hs, Function.update_of_ne hs]
end GlobalTheory.FlagZ
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic
namespace GlobalTheory.FlagZ
section Minor
variable {N : ℕ} {A B : Type} [CommRing A] [CommRing B]
end Minor
end GlobalTheory.FlagZ
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic
namespace GlobalTheory.FlagZ
section Part
variable {ι κ : Type} [Fintype ι] [Finite κ] {N : ℕ} (a : κ → ι) (l : κ → Fin (N + 1))
  {A B : Type} [CommRing A] [CommRing B]
omit [Fintype ι]
end Part
end GlobalTheory.FlagZ
end
end
section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG)
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] {N : ℕ} {Y Z : Scheme.{0}}
section
variable {φ : Y ⟶ PSpace R N} {W V : Y.Opens} {i j k : Fin (N + 1)} {hi : W ≤ φ ⁻¹ᵁ chart R N i}
  {hj : W ≤ φ ⁻¹ᵁ chart R N j}
end
end GlobalTheory.ProjSpace
end
end
section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG IsProjOver)
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.ProjFrac
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] {N : ℕ} {A B : Type} [CommRing A] [CommRing B] {Y Z : Scheme.{0}}
section
variable (c : R →+* A) (v : Fin (N + 1) → A) (hv : Ideal.span (Set.range v) = ⊤)
end
end GlobalTheory.ProjSpace
end
end
section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG IsProjOver)
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.ProjFrac
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] {N : ℕ} {A B : Type} [CommRing A] [CommRing B] {Y Z : Scheme.{0}}
section
variable (c : R →+* A) (v : Fin (N + 1) → A) (hv : Ideal.span (Set.range v) = ⊤)
end
end GlobalTheory.ProjSpace
end
end
section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB res pullU)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG lbPow LBIso)
open GlobalTheory.ProjFrac GlobalTheory.QCoh.Qcqs
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.ProjSpace
variable (R : Type) [CommRing R] (N : ℕ)
end GlobalTheory.ProjSpace
end
end
section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (resG)
namespace GlobalTheory.ProjFrac
variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {𝒜}
section
variable {U V : (Proj 𝒜).Opens} {d d' : ℕ} {a b a' b' : A} {ha : a ∈ 𝒜 d} {hb : b ∈ 𝒜 d}
  {ha' : a' ∈ 𝒜 d'} {hb' : b' ∈ 𝒜 d'} {hU : U ≤ Proj.basicOpen 𝒜 b} {hU' : U ≤ Proj.basicOpen 𝒜 b'}
end
end GlobalTheory.ProjFrac
end
end
section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (resG)
namespace GlobalTheory.ProjFrac
variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {𝒜}
end GlobalTheory.ProjFrac
end
end
section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (resG)
namespace GlobalTheory.ProjFrac
variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {𝒜}
section
variable {U V : (Proj 𝒜).Opens} {d d' : ℕ} {a b a' b' : A} {ha : a ∈ 𝒜 d} {hb : b ∈ 𝒜 d}
  {ha' : a' ∈ 𝒜 d'} {hb' : b' ∈ 𝒜 d'} {hU : U ≤ Proj.basicOpen 𝒜 b} {hU' : U ≤ Proj.basicOpen 𝒜 b'}
variable {U V : (Proj 𝒜).Opens} {d d' : ℕ} {a b a' b' : A} {ha : a ∈ 𝒜 d} {hb : b ∈ 𝒜 d}
  {ha' : a' ∈ 𝒜 d'} {hb' : b' ∈ 𝒜 d'} {hU : U ≤ Proj.basicOpen 𝒜 b}
  {hU' : U ≤ Proj.basicOpen 𝒜 b'}
end
end GlobalTheory.ProjFrac
end
end
section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG IsProjOver)
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.ProjFrac
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] {N : ℕ} {A B : Type} [CommRing A] [CommRing B] {Y Z : Scheme.{0}}
section
variable (c : R →+* A) (v : Fin (N + 1) → A) (hv : Ideal.span (Set.range v) = ⊤)
end
end GlobalTheory.ProjSpace
end
end
section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG IsProjOver)
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.ProjFrac
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] {N : ℕ} {A B : Type} [CommRing A] [CommRing B] {Y Z : Scheme.{0}}
section
variable (c : R →+* A) (v : Fin (N + 1) → A) (hv : Ideal.span (Set.range v) = ⊤)
end
end GlobalTheory.ProjSpace
end
end
section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG)
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] {N : ℕ} {Y Z : Scheme.{0}}
end GlobalTheory.ProjSpace
end
end
section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG)
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] {N : ℕ} {Y Z : Scheme.{0}}
end GlobalTheory.ProjSpace
end
end
section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG IsProjOver)
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.ProjFrac
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] {N : ℕ} {A B : Type} [CommRing A] [CommRing B] {Y Z : Scheme.{0}}
section
variable (c : R →+* A) (v : Fin (N + 1) → A) (hv : Ideal.span (Set.range v) = ⊤)
end
end GlobalTheory.ProjSpace
end
end
section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG IsProjOver)
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.ProjFrac
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] {N : ℕ} {A B : Type} [CommRing A] [CommRing B] {Y Z : Scheme.{0}}
section
variable (c : R →+* A) (v : Fin (N + 1) → A) (hv : Ideal.span (Set.range v) = ⊤)
end
end GlobalTheory.ProjSpace
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory.ProjSpace
namespace GlobalTheory.FlagZ
variable {N : ℕ} {A : Type} [CommRing A]
variable {ι κ : Type} (a : κ → ι) (l : κ → Fin (N + 1))
theorem isImmersion_plPt_cellGL : ∀ (ι κ : Type) [Fintype ι] [Finite κ] (N : ℕ) (a : κ → ι) (l : κ → Fin (N + 1))
    (w : ι → Equiv.Perm (Fin N)), IsImmersion (plPt a l (cellGL a l w)) := by
  intro ι κ _ _ N a l w
  choose b η hb using fun k => exists_det_lowMat_eq a l w (a k) (l k) _ (Fin.castLE_injective (l k).is_le)
  simp only [det_lowMat_lead] at hb
  let U : (Amb l).Opens := ⟨⋂ k, (Pi.π (fun k => PSpace ℤ (plDim N (l k))) k ⁻¹ᵁ chart ℤ _ (b k)).1,
    isOpen_iInter_of_finite fun k => (Pi.π (fun k => PSpace ℤ (plDim N (l k))) k ⁻¹ᵁ chart ℤ _ (b k)).2⟩
  have hU (k) : U ≤ Pi.π (fun k => PSpace ℤ (plDim N (l k))) k ⁻¹ᵁ chart ℤ _ (b k) :=
    fun y hy => Set.mem_iInter.1 hy k
  have hu (k) : IsUnit (plVec (cellGL a l w (a k)).1 (l k) (b k)) := IsUnit.of_mul_eq_one_right _ (hb k).symm
  have h₀ (k) : ⊤ ≤ (plPt a l (cellGL a l w) ≫ Pi.π _ k) ⁻¹ᵁ chart ℤ _ (b k) := by
    rw [plPt_π, pt_preimage_chart]
    exact fun y _ => mem_spOpen.2 fun hy => y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hy (hu k))
  have h : ⊤ ≤ plPt a l (cellGL a l w) ⁻¹ᵁ U := fun y hy => Set.mem_iInter.2 fun k => h₀ k hy
  refine isImmersion_of_X_mem_range _ U h fun x => ?_
  obtain ⟨k, c, ε, hx⟩ := exists_X_eq_plVec a l w x
  have e₁ := pullRatio_pt_top_mul (Int.castRingHom _) _ (span_plVec (cellGL a l w (a k)) (l k)) (b k) c (hu k)
    (plPt_π a l (cellGL a l w) k ▸ h₀ k)
  rw [← pullRatio_of_eq (plPt_π a l (cellGL a l w) k) (h₀ k), ← appLE_pullRatio (hi := hU k) _ h] at e₁
  have e₂ : plVec (cellGL a l w (a k)).1 (l k) (b k) = ((η k : ℤ) : CellRing a l) := by
    have := congrArg (((η k : ℤ) : CellRing a l) * ·) (hb k)
    simp only [mul_one, ← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul] at this
    exact this.symm
  rw [hx, map_mul, ← e₁, e₂, map_intCast, map_intCast]
  exact mul_mem (intCast_mem _ _) (mul_mem ⟨_, rfl⟩ (intCast_mem _ _))
end GlobalTheory.FlagZ
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
set_option maxHeartbeats 1000000
theorem solution : ∀ (ι κ : Type) [Fintype ι] [Finite κ] (N : ℕ) (a : κ → ι) (l : κ → Fin (N + 1)) (w : ι → Equiv.Perm (Fin N)), IsImmersion (plPt a l (cellGL a l w)) := by
  first | exact @GlobalTheory.FlagZ.isImmersion_plPt_cellGL | exact GlobalTheory.FlagZ.isImmersion_plPt_cellGL | (intros; apply GlobalTheory.FlagZ.isImmersion_plPt_cellGL <;> assumption)
