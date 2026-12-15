-- Prove2me | Definitions.hex_44.hex_bc.Def_BrownOzawa_BrownOzawa419
-- name    : BrownOzawa_BrownOzawa419
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:45:37.454118+00:00
-- url     : https://prove2.me/theorems/44bc1133-df3a-5db9-8d11-72997f4461c2
-- title:
--   The reduced crossed product in the regular representation
-- statement:
--   Let $G$ be a group acting on a unital C\*-algebra $A$ by ring automorphisms commuting with scalars and with the star (`StarAction`), and let $\rho : A \to B(H)$ be a unital \*-representation on a Hilbert space $H$. On $K = \ell^2(G, H)$, let $\tilde\rho(a)$ act by $(\tilde\rho(a)\xi)(i) = \rho(i^{-1} \cdot a)\,\xi(i)$ and $\lambda_g$ by $(\lambda_g \xi)(i) = \xi(g^{-1} i)$. The reduced crossed product `Cross ρ G` is the norm closure of the image of the skew group ring $A[G]$ under $\sum_g a_g u_g \mapsto \sum_g \tilde\rho(a_g)\lambda_g$ (`embed`), a C\*-subalgebra of $B(K)$. Assume $\rho$ is injective (faithful). Then `fourier ρ hρ g : Cross ρ G → A` is the continuous linear map with $\rho(\mathrm{fourier}_g(T)) = $ the $(1, g^{-1})$ block of $T$, so that $\mathrm{fourier}_g(\mathrm{embed}(x))$ is the $g$-th coefficient of $x$, and the expectation $E = \mathrm{fourier}_1$ (`expectation`). $u_g$ (`unitaryAt`) is the image of $1 \cdot u_g$. The bundle also builds `concrete`, the reduced crossed product as a `FourierModel` (see `BrownOzawa_BrownOzawa41`), the inclusion `incl : A → Cross ρ G`, and supporting lemmas (`adjoint`, `dense`, `block_embed`, `in_range`, `fourier_embed`, ...).
--
--   Source: N. P. Brown and N. Ozawa, *C\*-Algebras and Finite-Dimensional Approximations*, Graduate Studies in Mathematics 88, AMS, 2008, Proposition 4.1.9 (the canonical conditional expectation on a reduced crossed product). Lean proof by Rasmus Østergaard, with assistance from ChatGPT.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, AMS, 2008, Proposition 4.1.9

import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Algebra.SkewMonoidAlgebra.Lift
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpHolder
import Definitions.hex_93.hex_9c.Def_BrownOzawa_BrownOzawa41

noncomputable section
namespace BrownOzawa41.MatrixTest
open scoped CStarAlgebra
open CStarMatrix

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {n : Type*} [Fintype n] [DecidableEq n]

end BrownOzawa41.MatrixTest
end

noncomputable section
namespace BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Compatibility of the given action with the involution. -/
class StarAction (G A : Type*) [Group G] [CStarAlgebra A] [MulSemiringAction G A] : Prop where
  compatible : ∀ (g : G) (a : A), star (g • a) = g • star a

variable [StarAction G A]
abbrev K (G H : Type*) [NormedAddCommGroup H] := ↥(lp (fun _ : G => H) 2)
abbrev Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

def act (g : G) : A →⋆ₙₐ[ℂ] A where
  toFun a := g • a
  map_zero' := smul_zero g
  map_add' := smul_add g
  map_smul' c a := smul_comm g c a
  map_mul' := smul_mul' g
  map_star' := fun a => (StarAction.compatible g a).symm

def shift : G →* Op (K G H) where
  toFun g := LinearMap.mkContinuous
    { toFun := fun x => ⟨fun i => x (g⁻¹ * i), by
        have hp : 0 < (2 : ENNReal).toReal := by norm_num
        exact (memℓp_gen_iff hp).mpr ((Equiv.mulLeft g⁻¹).summable_iff.mpr
          ((memℓp_gen_iff hp).mp (lp.memℓp x)))⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    1 (fun x => by
      have hp : 0 < (2 : ENNReal).toReal := by norm_num
      rw [one_mul, lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp x]
      exact le_of_eq (congrArg (fun r : ℝ => r ^ (1 / (2 : ENNReal).toReal))
        ((Equiv.mulLeft g⁻¹).tsum_eq (fun i => ‖x i‖ ^ (2 : ENNReal).toReal))))
  map_one' := by
    ext x i
    change x ((1 : G)⁻¹ * i) = x i
    simp
  map_mul' := by
    intro g h
    ext x i
    change x ((g*h)⁻¹ * i) = x (h⁻¹ * (g⁻¹ * i))
    rw [mul_inv_rev, mul_assoc]

variable (ρ : A →⋆ₐ[ℂ] Op H)

def diagonal : A →ₐ[ℂ] Op (K G H) where
  toFun a := lp.mapCLM (E := fun _ : G => H) (F := fun _ => H) 2
    (fun i => ρ (i⁻¹ • a)) (norm_nonneg a)
    (fun i => (NonUnitalStarAlgHom.norm_apply_le ρ.toNonUnitalStarAlgHom (i⁻¹ • a)).trans
      (NonUnitalStarAlgHom.norm_apply_le (act i⁻¹) a))
  map_zero' := by
    ext x i
    change ρ (i⁻¹ • (0 : A)) (x i) = 0
    simp
  map_one' := by
    ext x i
    change ρ (i⁻¹ • (1 : A)) (x i) = x i
    simp
  map_add' := by
    intro a b
    ext x i
    change ρ (i⁻¹ • (a+b)) (x i) = ρ (i⁻¹ • a) (x i) + ρ (i⁻¹ • b) (x i)
    simp [smul_add]
  map_mul' := by
    intro a b
    ext x i
    change ρ (i⁻¹ • (a*b)) (x i) = ρ (i⁻¹ • a) (ρ (i⁻¹ • b) (x i))
    simp [smul_mul']
  commutes' := by
    intro c
    ext x i
    change ρ (i⁻¹ • algebraMap ℂ A c) (x i) = c • x i
    rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one, map_smul, map_one]
    rfl
end BrownOzawa41.Regular
end

noncomputable section
namespace BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [StarAction G A]
variable (ρ : A →⋆ₐ[ℂ] Op H)

def integrated : SkewMonoidAlgebra A G →ₐ[ℂ] Op (K G H) :=
  liftNCAlgHom (diagonal ρ) shift (by
    intro a g
    ext x i
    change ρ (i⁻¹ • (g • a)) (x (g⁻¹ * i)) = ρ ((g⁻¹ * i)⁻¹ • a) (x (g⁻¹ * i))
    rw [mul_inv_rev, inv_inv, mul_smul])

theorem monomial (g : G) (a : A) (x : K G H) (i : G) :
    integrated ρ (single g a) x i = ρ (i⁻¹ • a) (x (g⁻¹ * i)) := by
  change liftNC ((diagonal ρ : A →ₐ[ℂ] Op (K G H)) : A →+ Op (K G H))
    shift (single g a) x i = _
  rw [liftNC_single]
  rfl

theorem adjoint (z : SkewMonoidAlgebra A G) :
    integrated ρ (adj z) = star (integrated ρ z) := by
  induction z using SkewMonoidAlgebra.induction_on' with
  | add x y hx hy => rw [adj_add, map_add, hx, hy, map_add, star_add]
  | single g a =>
    rw [adj_single]
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_inner_left, lp.inner_eq_tsum,
      lp.inner_eq_tsum, ← (Equiv.mulLeft g).tsum_eq (fun i => inner ℂ (x i)
        (integrated ρ (single g a) y i))]
    apply tsum_congr
    intro i
    rw [monomial, monomial, inv_inv, show Equiv.mulLeft g i = g * i from rfl, inv_mul_cancel_left,
      mul_inv_rev, mul_smul, ← StarAction.compatible, ← StarAction.compatible,
      map_star, ContinuousLinearMap.star_eq_adjoint, adjoint_inner_left]

def polynomials : StarSubalgebra ℂ (Op (K G H)) where
  __ := (integrated ρ).range
  star_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨adj x, adjoint ρ x⟩

/-- Norm closure of the integrated regular representation. -/
def reduced := (polynomials (G := G) ρ).topologicalClosure

instance closedReduced : IsClosed (reduced (G := G) ρ : Set (Op (K G H))) :=
  (polynomials ρ).isClosed_topologicalClosure

abbrev Cross (G : Type*) [Group G] [MulSemiringAction G A] [SMulCommClass G ℂ A]
    [StarAction G A] := ↥(reduced (G := G) ρ)

def embed : SkewMonoidAlgebra A G →ₐ[ℂ] Cross ρ G :=
  (integrated ρ).codRestrict (reduced ρ).toSubalgebra fun x =>
    subset_closure (Set.mem_range_self (f := integrated (G := G) ρ) x)

theorem dense : DenseRange (embed (G := G) ρ) := by
  let s := Set.range (integrated (G := G) ρ)
  exact ((denseRange_inclusion_iff (subset_closure (s := s))).2 Set.Subset.rfl).comp
    (Set.rangeFactorization_surjective (f := integrated (G := G) ρ)).denseRange
    (continuous_inclusion subset_closure)

def block (i k : G) (T : Cross ρ G) : Op H :=
  (lp.evalCLM ℂ (fun _ : G => H) 2 i).comp
    (T.val.comp (lp.singleContinuousLinearMap ℂ (fun _ : G => H) 2 k))

theorem continuous_block (i k : G) : Continuous (block ρ i k) :=
  continuous_const.clm_comp (continuous_subtype_val.clm_comp continuous_const)

theorem block_embed (i k : G) (x : SkewMonoidAlgebra A G) :
    block ρ i k (embed ρ x) = ρ (i⁻¹ • x.coeff (i * k⁻¹)) := by
  induction x using SkewMonoidAlgebra.induction_on' with
  | add x y hx hy =>
    rw [map_add, coeff_add, Finsupp.add_apply, smul_add, map_add, ← hx, ← hy]
    rfl
  | single g a =>
    apply ContinuousLinearMap.ext
    intro v
    change integrated ρ (single g a) (lp.single (E := fun _ : G => H) 2 k v) i = _
    rw [monomial, lp.single_apply, coeff_single, Finsupp.single_apply, Pi.single_apply]
    have he : g⁻¹ * i = k ↔ g = i * k⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq, eq_comm]
    by_cases h : g = i * k⁻¹
    · simp [h]
    · simp [h, mt he.mp h]
end BrownOzawa41.Regular
end

noncomputable section
namespace BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [StarAction G A]
variable (ρ : A →⋆ₐ[ℂ] Op H)
variable (hρ : Function.Injective ρ)

include hρ in
theorem iso : Isometry ρ := NonUnitalStarAlgHom.isometry ρ.toNonUnitalStarAlgHom hρ

include hρ in
theorem in_range (g : G) (T : Cross ρ G) : block ρ 1 g⁻¹ T ∈ Set.range ρ := by
  refine (dense ρ).induction_on T ?_ ?_
  · exact (iso ρ hρ).isClosedEmbedding.isClosed_range.preimage (continuous_block ρ 1 g⁻¹)
  · intro x
    rw [block_embed]
    exact Set.mem_range_self _

def fourier (g : G) : Cross ρ G →L[ℂ] A where
  toFun T := (in_range ρ hρ g T).choose
  map_add' X Y := by
    apply hρ
    rw [map_add, (in_range ρ hρ g (X+Y)).choose_spec, (in_range ρ hρ g X).choose_spec,
      (in_range ρ hρ g Y).choose_spec]
    rfl
  map_smul' c X := by
    apply hρ
    rw [map_smul, (in_range ρ hρ g (c • X)).choose_spec, (in_range ρ hρ g X).choose_spec]
    rfl
  cont := by
    apply (iso ρ hρ).isEmbedding.continuous_iff.mpr
    exact (continuous_block ρ 1 g⁻¹).congr fun T => (in_range ρ hρ g T).choose_spec.symm

theorem fourier_embed (g : G) (x : SkewMonoidAlgebra A G) :
    fourier ρ hρ g (embed ρ x) = x.coeff g := by
  apply hρ
  exact (in_range ρ hρ g (embed ρ x)).choose_spec.trans (by simp [block_embed])

end BrownOzawa41.Regular
end

noncomputable section
namespace BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [StarAction G A]
variable (ρ : A →⋆ₐ[ℂ] Op H)
variable (hρ : Function.Injective ρ)

def concrete : FourierModel G A (Cross ρ G) where
  j := (embed ρ).toRingHom
  dense := dense ρ
  adjoint x := Subtype.ext (adjoint ρ x)
  c := fourier ρ hρ
  coeff := fourier_embed ρ hρ

variable [PartialOrder A] [StarOrderedRing A]

end BrownOzawa41.Regular
end

noncomputable section
namespace BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [StarAction G A]
variable (ρ : A →⋆ₐ[ℂ] Op H)
variable (hρ : Function.Injective ρ)

def incl : A →⋆ₐ[ℂ] Cross ρ G where
  toFun a := embed ρ (single 1 a)
  map_one' := by rw [single_one_one, map_one]
  map_zero' := by simp
  map_mul' := by intros; rw [← map_mul, single_mul_single]; simp
  map_add' := by intros; rw [← map_add, single_add]
  commutes' c := (embed ρ).commutes c
  map_star' a := by
    have e : embed (G := G) ρ (adj (single 1 a)) = star (embed ρ (single 1 a)) :=
      Subtype.ext (adjoint ρ _)
    simpa using e

def unitaryAt (g : G) : Cross ρ G := embed ρ (single g 1)

abbrev expectation : Cross ρ G →L[ℂ] A := (concrete (G := G) ρ hρ).E

variable [PartialOrder A] [StarOrderedRing A]
local instance crossOrder : PartialOrder (Cross ρ G) := CStarAlgebra.spectralOrder _
local instance crossStarOrder : StarOrderedRing (Cross ρ G) := CStarAlgebra.spectralOrderedRing _

set_option maxHeartbeats 1500000

include hρ

end BrownOzawa41.Regular
end


