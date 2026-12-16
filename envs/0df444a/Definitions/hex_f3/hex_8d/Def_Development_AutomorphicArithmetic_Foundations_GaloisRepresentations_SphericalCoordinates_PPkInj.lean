-- Prove2me | Definitions.hex_f3.hex_8d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PPkInj
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PPkInj
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T12:35:50.165685+00:00
-- url     : https://prove2.me/theorems/f38dad66-7da3-5993-a5f5-3f659c73729e
-- title:
--   PPk Inj
-- statement:
--   Definitions and structural lemmas for PPk Inj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PPkInj.lean

import Definitions.hex_2f.hex_97.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PFrameEx
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.PELU GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo Polynomial
open scoped Matrix TensorProduct Classical
open UpperTheory.Gal.W2
noncomputable section
namespace UpperTheory.Gal.W2.PeriodInjective
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}
abbrev MF (G : HTGroup p) : Type := ∀ w : Fin G.m, Matrix (Fin G.n) (Fin G.n) (G.Fw w)
def IntM (A : MF G) : Prop := ∀ w i j, ‖(A w i j : PadicAlgCl p)‖ ≤ 1
def mv (A : MF G) (z : Loc G) : Loc G := fun w => A w *ᵥ z w
def sc (k : ℕ) (A : MF G) : MF G := fun w => (p ^ k) • A w
variable {D : Datum p} {L : Link D G} {β : G.Cˣ}
def Pm (g : Gp G) : MF G :=
  fun w => (((g.2 w)⁻¹ : GL (Fin G.n) (G.Fw w)) : Matrix (Fin G.n) (Fin G.n) (G.Fw w))
def Gm (g : Gp G) : MF G := fun w => (g.2 w : Matrix (Fin G.n) (Fin G.n) (G.Fw w))
def sca (t : ℚ_[p]) (w : Fin G.m) : G.Fw w := algebraMap ℚ_[p] (G.Fw w) t
def Bm (d : ∀ w : Fin G.m, G.Fw w) (g : Gp G) : MF G :=
  fun w => (d w * sca ((g.1⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) w) • (Gm g w)ᵀ
def Qi (d : ∀ w : Fin G.m, G.Fw w) (g : Gp G) : MF G :=
  fun w => (sca (g.1 : ℚ_[p]) w * (d w)⁻¹) • (Pm g w)ᵀ
end UpperTheory.Gal.W2.PeriodInjective


