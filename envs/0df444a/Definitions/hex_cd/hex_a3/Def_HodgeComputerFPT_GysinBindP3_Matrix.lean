-- Prove2me | Definitions.hex_cd.hex_a3.Def_HodgeComputerFPT_GysinBindP3_Matrix
-- name    : HodgeComputerFPT_GysinBindP3_Matrix
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:48:38.659874+00:00
-- url     : https://prove2.me/theorems/cda3b359-8853-5da6-a058-bff908c4f678
-- title:
--   HodgeComputer definitions: GysinBindP3 Matrix
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GysinBindP3_Matrix` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGysinBindP3.lean

import Definitions.hex_c5.hex_01.Def_HodgeComputerFPT_GysinBindP3_Geom
import Theorems.hex_70.hex_45.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_part1
import Theorems.hex_12.hex_0c.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_omega

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace
open HodgeComputer.CechDeRham FptCech FptNormContactSeed FptNormContactMap FptGysinClass FptGysinBindAlg FptGysinBindChart
open scoped TensorProduct

namespace FptGysinBindP3

private lemma coordP3_self (k : Fin 4) : coordP3 k k = 1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.coordP3_self k
private lemma dehomP3_X (k j : Fin 4) : dehomP3 k (MvPolynomial.X j) = coordP3 k j :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.dehomP3_X k j

namespace ArtSysR1

def g8 (S : ArtSysR1) (a : Fin 8) : MvPolynomial (Fin 4) R1 :=
  if h : a.1 < 4 then (MvPolynomial.X ⟨a.1, h⟩) ^ S.N
  else S.f ⟨a.1 - 4, by omega⟩

/-- Degrees of `g8`: `N` for `a < 4`, `d (a - 4)` for `a ≥ 4`. -/
def d8 (S : ArtSysR1) (a : Fin 8) : ℕ :=
  if h : a.1 < 4 then S.N else S.d ⟨a.1 - 4, by omega⟩

/-- 8×4 transformation matrix `Q8`: rows `0..3` are `A`, rows `4..7` are `I₄`. -/
def Q8 (S : ArtSysR1) (a : Fin 8) (j : Fin 4) : MvPolynomial (Fin 4) R1 :=
  if h : a.1 < 4 then S.A ⟨a.1, h⟩ j
  else if (⟨a.1 - 4, by omega⟩ : Fin 4) = j then 1 else 0

lemma g8_castAdd (S : ArtSysR1) (i : Fin 4) : S.g8 (i.castAdd 4) = (MvPolynomial.X i) ^ S.N := by
  unfold g8; simp [i.2]

lemma g8_natAdd (S : ArtSysR1) (j : Fin 4) : S.g8 (j.natAdd 4) = S.f j := by
  unfold g8
  have hnot : ¬ (j.natAdd 4).1 < 4 := by simp
  simp only [hnot, ↓reduceDIte]
  congr 1; ext; simp

def detQ8 (S : ArtSysR1) (a : Fin 4 → Fin 8) : MvPolynomial (Fin 4) R1 :=
  Matrix.det (Matrix.of fun r c : Fin 4 => S.Q8 (a r) c)

abbrev e32 : Fin 8 × Fin 4 ≃ Fin 32 := finProdFinEquiv

/-- The 32 basic affine opens `open32 (a, k) = basicOpen (dehomP3 k (g8 a)) ⊆ rectP3 k`. -/
def open32 (S : ArtSysR1) (ak : Fin 8 × Fin 4) : U1_x_P3.Opens :=
  U1_x_P3.basicOpen (secToΓ sU1xP3 (rectP3 ak.2) (dehomP3 ak.2 (S.g8 ak.1)))

lemma open32_le_rectP3 (S : ArtSysR1) (ak : Fin 8 × Fin 4) : S.open32 ak ≤ rectP3 ak.2 :=
  U1_x_P3.basicOpen_le _

lemma isAffineOpen_open32 (S : ArtSysR1) (ak : Fin 8 × Fin 4) : IsAffineOpen (S.open32 ak) :=
  (isAffineOpen_rectP3 ak.2).basicOpen _

lemma open32_std_eq_rectP3 (S : ArtSysR1) (k : Fin 4) :
    S.open32 (k.castAdd 4, k) = rectP3 k := by
  dsimp only [open32]
  rw [S.g8_castAdd k, map_pow, dehomP3_X, coordP3_self, one_pow]
  exact Scheme.basicOpen_of_isUnit U1_x_P3 (show IsUnit (secToΓ sU1xP3 (rectP3 k) 1) from by
    rw [map_one]; exact isUnit_one)

abbrev cov32 (S : ArtSysR1) : FinAffineCover U1_x_P3 where
  m := 32
  open_ a := S.open32 (e32.symm a)
  isAffine a := S.isAffineOpen_open32 (e32.symm a)
  covers := by
    rw [eq_top_iff, ← iSup_rectP3_eq_top]
    refine iSup_le fun k => ?_
    refine le_iSup_of_le (e32 (k.castAdd 4, k)) ?_
    change rectP3 k ≤ S.open32 (e32.symm (e32 (k.castAdd 4, k)))
    rw [Equiv.symm_apply_apply, S.open32_std_eq_rectP3 k]

abbrev covArt16P3 (S : ArtSysR1) : FinAffineCover U1_x_P3 where
  m := 16
  open_ a := S.open32 ((e16.symm a).1.natAdd 4, (e16.symm a).2)
  isAffine a := S.isAffineOpen_open32 _
  covers := by
    rw [eq_top_iff, ← iSup_rectP3_eq_top]
    refine iSup_le fun k => ?_
    have hone : (1 : Sec sU1xP3 (rectP3 k)) ∈
        Ideal.span (Set.range fun j : Fin 4 => dehomP3 k (S.f j)) := by
      have h1 : (1 : Sec sU1xP3 (rectP3 k)) = dehomP3 k ((MvPolynomial.X k : MvPolynomial (Fin 4) R1) ^ S.N) := by
        rw [map_pow, dehomP3_X, coordP3_self, one_pow]
      rw [h1, S.hA k, map_sum]
      exact Ideal.sum_mem _ fun j _ => by
        rw [map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    rw [← iSup_basicOpen_eq_of_one_mem (isAffineOpen_rectP3 k) (fun j => dehomP3 k (S.f j)) hone]
    refine iSup_le fun j => ?_
    refine le_iSup_of_le (e16 (j, k)) ?_
    change U1_x_P3.basicOpen (secToΓ sU1xP3 (rectP3 k) (dehomP3 k (S.f j))) ≤
      S.open32 ((e16.symm (e16 (j, k))).1.natAdd 4, (e16.symm (e16 (j, k))).2)
    rw [Equiv.symm_apply_apply]
    dsimp only [open32]
    rw [S.g8_natAdd j]

/-- Refinement `ρArt : covArt16P3 → cov32` (`(j, k) ↦ (j + 4, k)`). -/
def ρArt (a : Fin 16) : Fin 32 :=
  e32 ((e16.symm a).1.natAdd 4, (e16.symm a).2)

lemma hρArt (S : ArtSysR1) (a : Fin 16) : S.covArt16P3.open_ a ≤ S.cov32.open_ (ρArt a) := by
  dsimp only [covArt16P3, cov32, ρArt]
  rw [Equiv.symm_apply_apply]

/-- Refinement `ρStd : rectP3Cover → cov32` (`k ↦ (k, k)`). -/
def ρStd (k : Fin 4) : Fin 32 :=
  e32 (k.castAdd 4, k)

lemma hρStd (S : ArtSysR1) (k : Fin 4) : rectP3Cover.open_ k ≤ S.cov32.open_ (ρStd k) := by
  dsimp only [rectP3Cover, cov32, ρStd]
  rw [Equiv.symm_apply_apply, S.open32_std_eq_rectP3 k]

def matScalar (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1) (k : Fin 4) {W : U1_x_P3.Opens}
    (hW : W ≤ rectP3 k) (a : Fin 4 → Fin 8) : Sec sU1xP3 W :=
  open Classical in
  if hu : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hW (dehomP3 k (S.g8 (a r)))) then
    secRes sU1xP3 hW (dehomP3 k (P * S.detQ8 a)) * ∏ r : Fin 4, (hu r).unit⁻¹.1
  else 0

def matCocycle32 (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1) :
    (cechDeRhamBicomplex sU1xP3 S.cov32).totObj 7 :=
  fun p q _ =>
    if h : p = 4 ∧ q = 3 then by
      rcases h with ⟨rfl, rfl⟩
      intro α
      let k0 := (e32.symm (α 0)).2
      have hk0 : opensInter S.cov32.open_ α ≤ rectP3 k0 :=
        (opensInter_le S.cov32.open_ α 0).trans (S.open32_le_rectP3 _)
      exact dtMulOmegaP3 k0 hk0 (S.matScalar P k0 hk0 fun r => (e32.symm (α r)).1)
    else 0

def artCocycle16P3 (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1) :
    (cechDeRhamBicomplex sU1xP3 S.covArt16P3).totObj 7 :=
  (refinementMap sU1xP3 S.cov32 S.covArt16P3 ρArt S.hρArt).f (Int.ofNat 7) (S.matCocycle32 P)

def stdCocycle4P3 (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1) :
    (cechDeRhamBicomplex sU1xP3 rectP3Cover).totObj 7 :=
  (refinementMap sU1xP3 S.cov32 rectP3Cover ρStd S.hρStd).f (Int.ofNat 7) (S.matCocycle32 P)

end ArtSysR1

universe u v

structure GysinBindP3MatAlgBundle : Prop where
  permDetR_id : ∀ (R : Type u) [CommRing R], permDetR R id = 1
  permDetR_map : ∀ {R : Type u} {S : Type v} [CommRing R] [CommRing S] (φ : R →+* S) (α : Fin 4 → Fin 4),
    φ (permDetR R α) = permDetR S α
  permDetR_map_algHom : ∀ {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) (α : Fin 4 → Fin 4), φ (permDetR R α) = permDetR S α
  permDetR_eq_zero_of_not_injective : ∀ {R : Type u} [CommRing R] {α : Fin 4 → Fin 4},
    ¬ Function.Injective α → permDetR R α = 0
  permDetR_of_perm : ∀ {R : Type u} [CommRing R] (σ : Equiv.Perm (Fin 4)),
    permDetR R σ = (Equiv.Perm.sign σ : R)
  det_submatrix_row_eq_permDetR_mul_det : ∀ {R : Type u} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) (α : Fin 4 → Fin 4),
    Matrix.det (Matrix.of fun r c : Fin 4 => M (α r) c) = permDetR R α * M.det
  bridge6_art_eq_zero_of_not_injective : ∀ {A : Type u} [CommRing A]
    (f : Fin 6 → A) (q5 wu : A) {j : Fin 4 → Fin 4}, ¬ Function.Injective j →
    bridge6 f q5 wu (artIdx (j 0)) (artIdx (j 1)) (artIdx (j 2)) (artIdx (j 3)) = 0
  bridge6_art_of_injective : ∀ {A : Type u} [CommRing A]
    (f : Fin 6 → A) (q5 wu : A) {j : Fin 4 → Fin 4}, Function.Injective j →
    ∀ (u0 : IsUnit (f 0)) (u1 : IsUnit (f 1)) (u4 : IsUnit (f 4)) (u5 : IsUnit q5),
    bridge6 f q5 wu (artIdx (j 0)) (artIdx (j 1)) (artIdx (j 2)) (artIdx (j 3)) =
      permDetR A j * (f 3 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1 * u5.unit⁻¹.1)
  laplace_col0_comb_eq_zero : ∀ {R : Type u} [CommRing R]
    (g : Fin 5 → R) (Q : Fin 5 → Fin 4 → R) (c : Fin 4 → R),
    (∀ r : Fin 5, g r = ∑ k : Fin 4, Q r k * c k) →
    ∑ m : Fin 5, (-1 : R) ^ m.1 * g m *
      Matrix.det (Matrix.of fun r k : Fin 4 => Q (m.succAbove r) k) = 0
  p3Open_inf_eq_basicOpen : ∀ (k ℓ : Fin 4),
    p3Open ℓ ⊓ p3Open k = P3_K.basicOpen (secToΓ sP3 (p3Open k) (p3ChartSecEquiv k (p3CoordAlg k ℓ)))
  d8_castAdd : ∀ (S : ArtSysR1) (i : Fin 4), S.d8 (i.castAdd 4) = S.N
  d8_natAdd : ∀ (S : ArtSysR1) (j : Fin 4), S.d8 (j.natAdd 4) = S.d j
  Q8_castAdd : ∀ (S : ArtSysR1) (i j : Fin 4), S.Q8 (i.castAdd 4) j = S.A i j
  Q8_natAdd : ∀ (S : ArtSysR1) (i j : Fin 4), S.Q8 (i.natAdd 4) j = if i = j then 1 else 0
  g8_homog : ∀ (S : ArtSysR1) (a : Fin 8), (S.g8 a).IsHomogeneous (S.d8 a)
  g8_eq_sum : ∀ (S : ArtSysR1) (a : Fin 8), S.g8 a = ∑ j : Fin 4, S.Q8 a j * S.f j
  detQ8_natAdd : ∀ (S : ArtSysR1) (j : Fin 4 → Fin 4),
    S.detQ8 (fun r => (j r).natAdd 4) = permDetR (MvPolynomial (Fin 4) R1) j
  detQ8_castAdd : ∀ (S : ArtSysR1) (i : Fin 4 → Fin 4),
    S.detQ8 (fun r => (i r).castAdd 4) = permDetR (MvPolynomial (Fin 4) R1) i * S.A.det
  P_mul_detQ8_homog : ∀ (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1),
    P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4) → ∀ (a : Fin 4 → Fin 8),
    (P * S.detQ8 a).IsHomogeneous ((∑ r : Fin 4, S.d8 (a r)) - 4) ∧
      (P * S.detQ8 a = 0 ∨ 4 ≤ ∑ r : Fin 4, S.d8 (a r))
  isUnit_g8_on_open32 : ∀ (S : ArtSysR1) (ak : Fin 8 × Fin 4),
    IsUnit (secRes sU1xP3 (S.open32_le_rectP3 ak) (dehomP3 ak.2 (S.g8 ak.1)))
  isUnit_g8_on_inter : ∀ (S : ArtSysR1) {k0 : Fin 4} {ak : Fin 8 × Fin 4} {W : U1_x_P3.Opens}
    (hk0 : W ≤ rectP3 k0), W ≤ S.open32 ak →
    IsUnit (secRes sU1xP3 hk0 (dehomP3 k0 (S.g8 ak.1)))
  open32_inf_rectP3_eq_basicOpen : ∀ (S : ArtSysR1) (a : Fin 8) (ℓ k : Fin 4),
    ∃ g : Sec sU1xP3 (rectP3 k),
      S.open32 (a, ℓ) ⊓ rectP3 k = U1_x_P3.basicOpen (secToΓ sU1xP3 (rectP3 k) g)
  cov32_opensInter_isLocalization : ∀ (S : ArtSysR1) {q : ℕ} (α : Fin (q + 1) → Fin 32),
    let k0 := (ArtSysR1.e32.symm (α 0)).2
    ∃ g : Sec sU1xP3 (rectP3 k0),
      letI : Algebra (Sec sU1xP3 (rectP3 k0)) (Sec sU1xP3 (opensInter S.cov32.open_ α)) :=
        (secRes sU1xP3 ((opensInter_le S.cov32.open_ α 0).trans (S.open32_le_rectP3 _))).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sU1xP3 (opensInter S.cov32.open_ α))
  matScalar_eq_of_isUnit : ∀ (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1) (k : Fin 4)
    {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k) (a : Fin 4 → Fin 8)
    (hu : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hW (dehomP3 k (S.g8 (a r))))),
    S.matScalar P k hW a =
      secRes sU1xP3 hW (dehomP3 k (P * S.detQ8 a)) * ∏ r : Fin 4, (hu r).unit⁻¹.1
  matScalar_res : ∀ (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1) (k : Fin 4)
    {W V : U1_x_P3.Opens} (hW : W ≤ rectP3 k) (hVW : V ≤ W) (a : Fin 4 → Fin 8),
    (∀ r : Fin 4, IsUnit (secRes sU1xP3 hW (dehomP3 k (S.g8 (a r))))) →
    secRes sU1xP3 hVW (S.matScalar P k hW a) = S.matScalar P k (hVW.trans hW) a
  dtMulOmegaP3_matScalar_chart_change : ∀ (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1),
    P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4) → ∀ (k ℓ : Fin 4)
    {W : U1_x_P3.Opens} (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ) (a : Fin 4 → Fin 8),
    dtMulOmegaP3 ℓ hℓ (S.matScalar P ℓ hℓ a) = dtMulOmegaP3 k hk (S.matScalar P k hk a)
  matCocycle32_eq_zero_of_ne : ∀ (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    {p q : ℕ} (hpq : PLift (p + q = 7)), ¬ (p = 4 ∧ q = 3) →
    (S.matCocycle32 P p q hpq : cechObj sU1xP3 S.cov32.open_ p q) = 0
  matCocycle32_apply_eq_zero_of_ne : ∀ (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    {p q : ℕ} (hpq : PLift (p + q = 7)), ¬ (p = 4 ∧ q = 3) →
    ∀ (α : Fin (q + 1) → Fin S.cov32.m), S.matCocycle32 P p q hpq α = 0

structure GysinBindP3MatClosedBundle : Prop where
  matCocycle32_closed : ∀ (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1),
    P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4) →
    (cechDeRhamBicomplex sU1xP3 S.cov32).totD 7 (S.matCocycle32 P) = 0
  artCocycle16P3_closed : ∀ (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1),
    P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4) →
    (cechDeRhamBicomplex sU1xP3 S.covArt16P3).totD 7 (S.artCocycle16P3 P) = 0
  stdCocycle4P3_closed : ∀ (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1),
    P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4) →
    (cechDeRhamBicomplex sU1xP3 rectP3Cover).totD 7 (S.stdCocycle4P3 P) = 0
  artCocycle16P3_apply_43 : ∀ (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1),
    P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4) → ∀ (α : Fin 4 → Fin 16),
    let k0 := (e16.symm (α 0)).2
    let W := opensInter S.covArt16P3.open_ α
    let hk0 : W ≤ rectP3 k0 := (opensInter_le S.covArt16P3.open_ α 0).trans (S.open32_le_rectP3 _)
    S.artCocycle16P3 P 4 3 ⟨rfl⟩ α =
      dtMulOmegaP3 k0 hk0 (S.matScalar P k0 hk0 fun r => (e16.symm (α r)).1.natAdd 4)
  stdCocycle4P3_apply_43 : ∀ (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1),
    P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4) → ∀ (α : Fin 4 → Fin 4),
    let k0 := α 0
    let W := opensInter rectP3Cover.open_ α
    let hk0 : W ≤ rectP3 k0 := opensInter_le rectP3Cover.open_ α 0
    S.stdCocycle4P3 P 4 3 ⟨rfl⟩ α =
      dtMulOmegaP3 k0 hk0 (S.matScalar P k0 hk0 fun r => (α r).castAdd 4)

structure GysinBindP3PublicPreBundle : Prop where
  gensArtR1_homog : ∀ j : Fin 4, (gensArtR1 j).IsHomogeneous (degsArt4 j)
  r1OneFormCocycle_eq_zero_of_ne : ∀ (c : R1) {p q : ℕ} (hpq : PLift (p + q = 1)),
    ¬ (p = 1 ∧ q = 0) → (r1OneFormCocycle c p q hpq : cechObj (curveU1.ι ≫ sC) curveU1Cover1.open_ p q) = 0
  r1OneFormCocycle_apply_eq_zero_of_ne : ∀ (c : R1) {p q : ℕ} (hpq : PLift (p + q = 1)),
    ¬ (p = 1 ∧ q = 0) → ∀ (α : Fin (q + 1) → Fin curveU1Cover1.m), r1OneFormCocycle c p q hpq α = 0
  r1OneFormCocycle_closed : ∀ c : R1,
    (cechDeRhamBicomplex (curveU1.ι ≫ sC) curveU1Cover1).totD 1 (r1OneFormCocycle c) = 0
  sum_diagExpP3 : ∀ {N : ℕ}, 1 ≤ N → ∑ j : Fin 4, diagExpP3 N j = 4 * N - 4
  isUnit_p3Coord_on_inter : ∀ {k0 ℓ : Fin 4} {W : P3_K.Opens} (hk0 : W ≤ p3Open k0), W ≤ p3Open ℓ →
    IsUnit (secRes sP3 hk0 (p3ChartSecEquiv k0 (p3CoordAlg k0 ℓ)))
  stdEulerCocycle_eq_zero_of_ne : ∀ (N : ℕ) (e : Fin 4 →₀ ℕ) {p q : ℕ} (hpq : PLift (p + q = 6)),
    ¬ (p = 3 ∧ q = 3) → (stdEulerCocycle N e p q hpq : cechObj sP3 p3StdCover.open_ p q) = 0
  stdEulerCocycle_apply_eq_zero_of_ne : ∀ (N : ℕ) (e : Fin 4 →₀ ℕ) {p q : ℕ} (hpq : PLift (p + q = 6)),
    ¬ (p = 3 ∧ q = 3) → ∀ (α : Fin (q + 1) → Fin p3StdCover.m), stdEulerCocycle N e p q hpq α = 0
  stdEulerCocycle_apply_id_eq : ∀ {N : ℕ} (e : Fin 4 →₀ ℕ),
    let hk0 : opensInter p3StdCover.open_ (id : Fin 4 → Fin 4) ≤ p3Open 0 :=
      opensInter_le p3StdCover.open_ id 0
    ∀ (hu : ∀ j : Fin 4, IsUnit (secRes sP3 hk0 (p3ChartSecEquiv 0 (p3CoordAlg 0 j)) ^ N)),
    stdEulerCocycle N e 3 3 ⟨rfl⟩ (id : Fin 4 → Fin 4) =
      ((∏ j : Fin 4, secRes sP3 hk0 (p3ChartSecEquiv 0 (p3CoordAlg 0 j)) ^ e j) *
        ∏ j : Fin 4, (hu j).unit⁻¹.1) • deRhamSecRes sP3 hk0 3 (omegaP3_P3 0)

structure GysinBindP3StdEulerAuxBundle : Prop where
  totDiff_omegaP3_P3_of_isLocalization : ∀ (k : Fin 4) {W : P3_K.Opens} (hW : W ≤ p3Open k)
    (g : Sec sP3 (p3Open k)),
    (letI : Algebra (Sec sP3 (p3Open k)) (Sec sP3 W) := (secRes sP3 hW).toRingHom.toAlgebra;
      IsLocalization.Away g (Sec sP3 W)) →
    ∀ (c : Sec sP3 W), deRhamTotalDiff K (Sec sP3 W) (c • (deRhamSecRes sP3 hW 3 (omegaP3_P3 k)).1) = 0
  p3StdCover_opensInter_isLocalization : ∀ {q : ℕ} (α : Fin (q + 1) → Fin 4),
    ∃ g : Sec sP3 (p3Open (α 0)),
      letI : Algebra (Sec sP3 (p3Open (α 0))) (Sec sP3 (opensInter p3StdCover.open_ α)) :=
        (secRes sP3 (opensInter_le p3StdCover.open_ α 0)).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sP3 (opensInter p3StdCover.open_ α))
  stdEulerScalar_eq_of_isUnit : ∀ (N : ℕ) (e : Fin 4 →₀ ℕ) (k : Fin 4) {W : P3_K.Opens}
    (hW : W ≤ p3Open k) (α : Fin 4 → Fin 4)
    (hu : ∀ r : Fin 4, IsUnit (secRes sP3 hW (p3ChartSecEquiv k (p3CoordAlg k (α r))) ^ N)),
    stdEulerScalar N e k hW α =
      (permDetR (Sec sP3 W) α * ∏ j : Fin 4, secRes sP3 hW (p3ChartSecEquiv k (p3CoordAlg k j)) ^ e j) *
        ∏ r : Fin 4, (hu r).unit⁻¹.1
  stdEulerScalar_res : ∀ (N : ℕ) (e : Fin 4 →₀ ℕ) (k : Fin 4) {W V : P3_K.Opens}
    (hW : W ≤ p3Open k) (hVW : V ≤ W) (α : Fin 4 → Fin 4),
    (∀ r : Fin 4, IsUnit (secRes sP3 hW (p3ChartSecEquiv k (p3CoordAlg k (α r))) ^ N)) →
    secRes sP3 hVW (stdEulerScalar N e k hW α) = stdEulerScalar N e k (hVW.trans hW) α
  stdEulerForm_chart_change : ∀ {N : ℕ}, 1 ≤ N → ∀ (e : Fin 4 →₀ ℕ),
    ∑ j : Fin 4, e j = 4 * N - 4 → ∀ (k ℓ : Fin 4) {W : P3_K.Opens}
    (hk : W ≤ p3Open k) (hℓ : W ≤ p3Open ℓ) (α : Fin 4 → Fin 4),
    stdEulerScalar N e ℓ hℓ α • deRhamSecRes sP3 hℓ 3 (omegaP3_P3 ℓ) =
      stdEulerScalar N e k hk α • deRhamSecRes sP3 hk 3 (omegaP3_P3 k)

end FptGysinBindP3


