-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.Mult.pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:09:37.675796+00:00
-- url     : https://prove2.me/submissions/ac913bb3-0bea-4a99-99d7-46a50f7f889f

import Definitions.hex_8f.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MoveQkCore
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_f5.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsGenVal
import Theorems.hex_74.hex_88.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Ex_mul_u
import Theorems.hex_f9.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Ex_pow_b
import Theorems.hex_d0.hex_5f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_face__944b82dcaa95
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
section Ext
variable {A U : Type} [CommGroup A] [CommGroup U] {θ : A → A → A → U}
variable {h : IsCub θ} {c : A}
variable {X : Type} [AddCommGroup X]
private theorem isCub_theta_mul_left_relation (h : IsCub θ) (c c' b₁ b₂ : A) :
    θ c b₁ b₂ * θ c' b₁ b₂ * θ c c' (b₁ * b₂) = θ c c' b₁ * θ c c' b₂ * θ (c * c') b₁ b₂ := by
  have e1 := h.coc c c' b₁ b₂
  have e2 := h.coc c' b₁ b₂ c
  rw [h.s01 c (c' * b₁) b₂, h.s12 (c' * b₁) c b₂] at e1
  rw [h.s12 c' b₁ c, h.s01 c' c b₁, h.s12 c' (b₁ * b₂) c, h.s01 c' c (b₁ * b₂), h.s12 b₁ b₂ c,
    h.s01 b₁ c b₂] at e2
  apply Additive.ofMul.injective
  have e1' := congrArg Additive.ofMul e1
  have e2' := congrArg Additive.ofMul e2
  simp only [ofMul_mul] at e1' e2' ⊢
  linear_combination (norm := abel) -e1' - e2'
private theorem mul_inv_mul_eq_mul_inv_mul_of_factorizations {G : Type} [CommGroup G] (a' v' t s a v t₁ b w t₂ p q : G) (e : a' * p = a * b)
    (m : v' * q = v * w) (k : t₁ * t₂ * s = p * q * t) : a' * v' * t⁻¹ * s = a * v * t₁⁻¹ * (b * w * t₂⁻¹) := by
  apply Additive.ofMul.injective
  have e' := congrArg Additive.ofMul e
  have m' := congrArg Additive.ofMul m
  have k' := congrArg Additive.ofMul k
  simp only [ofMul_mul, ofMul_inv] at e' m' k' ⊢
  linear_combination (norm := abel) e' + m' + k'
end Ext
section Pt
variable {F : Type} [Field F] {X : Scheme.{0}} {M : LB X} {K K' : Type} [Fintype K] [Fintype K']
end Pt
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
section Fwd
variable {T : Over (Sp R)} (σ : T ⟶ TF (R := R) F) {y : T.left} {J : (T.left ⟶ D.P.A.left) → D.P.L.ι} (hJ : Good D.P.L y J)
end Fwd
variable {y : (TF (R := R) F).left} {J : ((TF (R := R) F).left ⟶ D.P.A.left) → D.P.L.ι} (hJ : Good D.P.L y J)
include hJ
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
end
end

set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {A U : Type} [CommGroup A] [CommGroup U] {θ : A → A → A → U}
variable {h : IsCub θ} {c : A}
variable {X : Type} [AddCommGroup X]
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace Mult
theorem _root_.solution {c : X → A} (hc : ∀ χ χ', c (χ + χ') = c χ * c χ') {b : A} {v : X → U} (m : Mult θ c b v) (n : ℕ) :
    Mult θ c (b ^ n) fun χ => ((⟨b, v χ⟩ : Ex h (c χ)) ^ n).u := by
  obtain ⟨m0, m2⟩ := m
  have hc0 : c 0 = 1 := by simpa using (hc 0 0).symm
  have z : ∀ k : ℕ, ((⟨b, v 0⟩ : Ex h (c 0)) ^ k).u = 1 := by
    intro k
    induction k with
    | zero => rw [pow_zero]; rfl
    | succ k ih =>
      have t : θ (c 0) (b ^ k) b = 1 := by rw [hc0]; exact h.face _ _
      rw [pow_succ, Ex.mul_u, Ex.pow_b, ih]
      show 1 * v 0 * (θ (c 0) (b ^ k) b)⁻¹ = 1
      rw [t, m0]; simp
  have main : ∀ k : ℕ, ∀ χ χ', ((⟨b, v (χ + χ')⟩ : Ex h (c (χ + χ'))) ^ k).u * θ (c χ) (c χ') (b ^ k) =
      ((⟨b, v χ⟩ : Ex h (c χ)) ^ k).u * ((⟨b, v χ'⟩ : Ex h (c χ')) ^ k).u := by
    intro k
    induction k with
    | zero =>
      intro χ χ'
      rw [pow_zero, pow_zero, pow_zero, pow_zero, h.face₃]
      rfl
    | succ k ih =>
      intro χ χ'
      have key := isCub_theta_mul_left_relation h (c χ) (c χ') (b ^ k) b
      rw [← hc] at key
      rw [pow_succ, pow_succ, pow_succ, pow_succ, Ex.mul_u, Ex.mul_u, Ex.mul_u, Ex.pow_b, Ex.pow_b, Ex.pow_b]
      exact mul_inv_mul_eq_mul_inv_mul_of_factorizations _ _ _ _ _ _ _ _ _ _ _ _ (ih χ χ') (m2 χ χ') key
  exact And.intro (z n) (fun χ χ' => main n χ χ')
end Mult
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
