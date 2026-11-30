-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.arc_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:24:24.215132+00:00
-- url     : https://prove2.me/submissions/f855fd63-96e4-48ed-a04a-916abb7380ba

import Definitions.hex_76.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapEvalPsPi
import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Theorems.hex_25.hex_4e.Thm_Formalism_MainNotions_N_Ln03_finalLevels_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {Lb : LevB W} {hR : Ring9 W} {uZ : ℤ_[PD.p]ˣ} {ιZ : ℤ_[PD.p] →+* O}
variable {T₁ T₂ : LocLat G Qp LL O} {C₁ : Coord W (baseIdOf hR) T₁} {C₂ : Coord W (baseIdOf hR) T₂}
  {F : LatHom T₁.L T₂.L} {c : ZMod n} {ell : ℕ} {H : ℕ → ℕ} {κ₁ κ₂ : PowerSeries O} {r₁ r₂ : ℕ}
  {lam₁ : Fin r₁ → Dc W T₁ c} {lam₂ : Fin r₂ → Dc W T₂ c}
namespace Formalism.MainNotions.N.Ln03
theorem _root_.solution (hC : CoordHom C₁ C₂ F)
    (Hy₁ : LvHyp Lb hR uZ ιZ C₁ c ell (Formalism.ExponentWindows.abelian₂ (baseIdOf hR).Bs.p H ell) κ₁ lam₁)
    (Hy₂ : LvHyp Lb hR uZ ιZ C₂ c ell (Formalism.ExponentWindows.abelian₂ (baseIdOf hR).Bs.p H ell) κ₂ lam₂)
    (Mh : MapHyp hR uZ ιZ F c) (ϖ : O) (j M g G₀ Sz η : ℕ) (kind : ℕ → Kind) (b : ℕ → ℕ)
    (e₁ : Fin r₁ → C₁.V) (e₂ : Fin r₂ → C₂.V) (P : (Fin r₁ → O) →ₗ[O] (Fin r₂ → O))
    (ls₁ : LevSteps Hy₁ ϖ j M g G₀ Sz η kind b e₁) (ls₂ : LevSteps Hy₂ ϖ j M g G₀ Sz η kind b e₂)
    (ms : MapSteps hC Hy₁ Hy₂ Mh j M g η kind b e₁ e₂ P) :
    E.FinalArc (latHomOf hC) c ell H LL (KsW W) (DeltaT PD.p) ϖ (W.χΓ W.gam) j M g G₀ Sz η kind b :=
  ⟨{ r₁ := r₁
     r₂ := r₂
     S₁ := lvData Hy₁ ((baseIdOf hR).Bs.ff' ell j M g) kind b η
     S₂ := lvData Hy₂ ((baseIdOf hR).Bs.ff' ell j M g) kind b η
     m := levelMapOf hC Hy₁ Hy₂ Mh j M g η kind b e₁ e₂ P ms
     D₁ := Dc W T₁ c
     D₂ := Dc W T₂ c
     R₁ := lvModel Hy₁ ((baseIdOf hR).Bs.ff' ell j M g) kind b η
     R₂ := lvModel Hy₂ ((baseIdOf hR).Bs.ff' ell j M g) kind b η
     e₁ := e₁
     e₂ := e₂
     lam₁ := lam₁
     lam₂ := lam₂
     U₁ := UL lam₁ kind b η
     U₂ := UL lam₂ kind b η },
   { lev₁ := finalLevels_of Hy₁ ϖ j M g G₀ Sz η kind b e₁ ls₁
     lev₂ := finalLevels_of Hy₂ ϖ j M g G₀ Sz η kind b e₂ ls₂
     mapFl := ms.mapFl
     cMap := ms.cMap
     prLIs := ms.prLIs }⟩
end Formalism.MainNotions.N.Ln03
