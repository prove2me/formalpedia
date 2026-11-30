-- Prove2me | Definitions.hex_f5.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsGenVal
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsGenVal
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T09:09:21.236946+00:00
-- url     : https://prove2.me/theorems/f52aba17-e0a0-4e7f-88a5-b632188f61a1
-- title:
--   Exists Gen Val
-- statement:
--   Definitions and structural lemmas for Exists Gen Val, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ExistsGenVal.lean

import Definitions.hex_8f.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MoveQkCore
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Theorems.hex_0d.hex_27.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_face__8d4277abb339
import Theorems.hex_d0.hex_5f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_face__944b82dcaa95
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
section Ext
variable {A U : Type} [CommGroup A] [CommGroup U] {θ : A → A → A → U}
@[ext] structure Ex (h : IsCub θ) (c : A) where

  b : A

  u : U
instance (h : IsCub θ) (c : A) : CommGroup (Ex h c) where
  mul p q := ⟨p.b * q.b, p.u * q.u * (θ c p.b q.b)⁻¹⟩
  one := ⟨1, 1⟩
  inv p := ⟨p.b⁻¹, p.u⁻¹ * θ c p.b p.b⁻¹⟩
  mul_assoc p q r := Ex.ext (_root_.mul_assoc _ _ _) (by
    show p.u * q.u * (θ c p.b q.b)⁻¹ * r.u * (θ c (p.b * q.b) r.b)⁻¹ = p.u * (q.u * r.u * (θ c q.b r.b)⁻¹) * (θ c p.b (q.b * r.b))⁻¹
    have e : ∀ x y, θ c x y = θ x y c := fun x y => by rw [h.s01, h.s12]
    have := congrArg Additive.ofMul (h.coc p.b q.b r.b c)
    apply Additive.ofMul.injective
    simp only [e, ofMul_mul, ofMul_inv] at this ⊢
    linear_combination (norm := abel) -this)
  one_mul p := Ex.ext (_root_.one_mul _) (by show 1 * p.u * (θ c 1 p.b)⁻¹ = p.u; rw [h.face₂]; simp)
  mul_one p := Ex.ext (_root_.mul_one _) (by show p.u * 1 * (θ c p.b 1)⁻¹ = p.u; rw [h.face₃]; simp)
  mul_comm p q := Ex.ext (mul_comm _ _) (by
    show p.u * q.u * (θ c p.b q.b)⁻¹ = q.u * p.u * (θ c q.b p.b)⁻¹
    rw [h.s12, mul_comm p.u])
  inv_mul_cancel p := Ex.ext (inv_mul_cancel _) (by
    show p.u⁻¹ * θ c p.b p.b⁻¹ * p.u * (θ c p.b⁻¹ p.b)⁻¹ = 1
    rw [h.s12 c p.b⁻¹, mul_right_comm p.u⁻¹]; simp)
variable {h : IsCub θ} {c : A}
variable {X : Type} [AddCommGroup X]
def Mult (θ : A → A → A → U) (c : X → A) (b : A) (v : X → U) : Prop :=
  v 0 = 1 ∧ ∀ χ χ', v (χ + χ') * θ (c χ) (c χ') b = v χ * v χ'
end Ext
section Pt
variable {F : Type} [Field F] {X : Scheme.{0}} {M : LB X} {K K' : Type} [Fintype K] [Fintype K']
end Pt
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
section Fwd
variable {T : Over (Sp R)} (σ : T ⟶ TF (R := R) F) {y : T.left} {J : (T.left ⟶ D.P.A.left) → D.P.L.ι} (hJ : Good D.P.L y J)
def gx (g : GtPtF D F) (χ : D.X) : Ex (isCub_cubV D.cub (T := T) hJ) (cP D T χ) := ⟨σ ≫ g.b, val (g.s χ) σ.left y J⟩
def ix (z χ : D.X) : Ex (isCub_cubV D.cub (T := T) hJ) (cP D T χ) :=
  ⟨cP D T z, val (D.tau z χ) (σ.left ≫ jFK (R := R) F) y J⟩
end Fwd
variable {y : (TF (R := R) F).left} {J : ((TF (R := R) F).left ⟶ D.P.A.left) → D.P.L.ι} (hJ : Good D.P.L y J)
include hJ
end ReciprocityTheory.ChartRestriction.G.Geo.Tor


