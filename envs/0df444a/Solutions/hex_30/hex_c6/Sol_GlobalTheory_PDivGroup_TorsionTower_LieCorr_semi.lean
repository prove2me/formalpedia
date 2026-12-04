-- Prove2me | solution 1 for GlobalTheory.PDivGroup.TorsionTower.LieCorr.semi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:13:35.348158+00:00
-- url     : https://prove2.me/submissions/b7c14f20-bff7-4ef6-99a0-9a4cada80286

import Mathlib
import Definitions.hex_fa.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBaseChangePtsBijective
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Theorems.hex_bc.hex_fd.Thm_GlobalTheory_PDivGroup_TorsionTower_LieCorr_semi_mod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct Coalgebra Bialgebra WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent OAct IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
open ReciprocityTheory.ChartRestriction.G.Semi (Gm)
open GlobalTheory.DeRham (spOver spOver_comp GrpMor)
open GlobalTheory.Cris (dp0)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} {O O' O'' : Type} [CommRing O] [CommRing O'] [CommRing O'']
open GlobalTheory.PDivGroup.TorsionTower
variable {G H K : PDivGroup p O} {A A₁ A₂ : Over (Sp O)} [GrpObj A] [GrpObj A₁] [GrpObj A₂]
variable (t : G.TorsionTower A) (t₁ : H.TorsionTower A₁)
variable {v v' : epsR O ⟶ A}
variable {t} {x x' : G.Lie}
namespace GlobalTheory.PDivGroup.TorsionTower
namespace LieCorr
theorem _root_.solution {σ : O →+* O'} [IsHausdorff (Ideal.span {(p : O')}) O'] {G' : PDivGroup p O'}
    {A' : Over (Sp O')} [GrpObj A'] {t' : G'.TorsionTower A'} {φ : A'.left ⟶ A.left}
    {s : SemiHom σ G' G}
    (hs : ∀ n, spMap (s.app n).toRingHom ≫ (t.y n).left = (t'.y n).left ≫ φ)
    {x' : G'.Lie} {v' : epsR O' ⟶ A'} (h : t.LieCorr x v) (h' : t'.LieCorr x' v')
    (e : v'.left ≫ φ = spMap (ReciprocityTheory.ChartRestriction.G.Chart.dualMapR σ) ≫ v.left) (w : G.omega) :
    x' (s.omega w) = σ (x w) :=
  sub_eq_zero.1 <| IsHausdorff.haus' (I := Ideal.span {(p : O')}) _ fun n => by
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, ← Ideal.Quotient.eq]
    exact h.semi_mod hs h' e w n
end LieCorr
end GlobalTheory.PDivGroup.TorsionTower
