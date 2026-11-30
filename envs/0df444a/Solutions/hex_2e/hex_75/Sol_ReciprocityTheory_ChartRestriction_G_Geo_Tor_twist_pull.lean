-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.twist_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:08:31.834585+00:00
-- url     : https://prove2.me/submissions/01fc7fce-f041-4341-9ce2-0ca5e04a6d4d

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_ef.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtPull
import Theorems.hex_7f.hex_6b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_wchart_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {L : LB A.left} {T T' : Over S} (h : T' ⊗ A ⟶ T ⊗ A) (hh : h ≫ snd T A = snd T' A)
    {ψ : T ⊗ A ⟶ T ⊗ A} {m : T ⊗ A ⟶ A} {hm : ψ ≫ snd T A = m} {ψ' : T' ⊗ A ⟶ T' ⊗ A} {m' : T' ⊗ A ⟶ A}
    {hm' : ψ' ≫ snd T' A = m'} (hψ : ψ' ≫ h = h ≫ ψ) {a b : ℤ}
    {α : LB.Gen (LB.LinComb L (K := Fin 2) ![(snd T A).left, m.left] ![a, -b])}
    {α' : LB.Gen (LB.LinComb L (K := Fin 2) ![(snd T' A).left, m'.left] ![a, -b])}
    (hα : ∀ {Z : Scheme.{0}} (r : Z ⟶ (T' ⊗ A).left) (z : Z) (j : Fin 2 → L.ι),
      r z ∈ LB.wchart L ![(snd T' A).left, m'.left] j →
        gm r z (LB.wchart L ![(snd T' A).left, m'.left] j) (α'.s j) =
          gm (r ≫ h.left) z (LB.wchart L ![(snd T A).left, m.left] j) (α.s j))
    {s : LB.Sec (LPow A L b T)} {s₁ : LB.Sec (LPow A L a T)} {s' : LB.Sec (LPow A L b T')}
    {s₁' : LB.Sec (LPow A L a T')} (hs : PullRel L b h s s') (hs₁ : PullRel L a h s₁ s₁')
    (tw : IsTwistPull A L ψ m hm a b α s s₁) : IsTwistPull A L ψ' m' hm' a b α' s' s₁' := by
  have e1 : h.left ≫ (snd T A).left = (snd T' A).left := by rw [← Over.comp_left, hh]
  have e2 : h.left ≫ m.left = m'.left := by
    rw [← Over.comp_left, ← hm, ← hm', ← Category.assoc, ← hψ, Category.assoc, hh]
  have e : ∀ k, (![(snd T' A).left, m'.left] : Fin 2 → _) k = h.left ≫ (![(snd T A).left, m.left] : Fin 2 → _) k := by
    intro k; fin_cases k
    · exact e1.symm
    · exact e2.symm
  have eψ : ψ'.left ≫ h.left = h.left ≫ ψ.left := by rw [← Over.comp_left, hψ, Over.comp_left]
  intro j
  refine fn_ext fun y hy => ?_
  have hy' := mem_wchart_pull e hy
  have t1 := congrArg (gs h.left y (LB.wchart L ![(snd T A).left, m.left] j)) (tw j)
  erw [gs_res _ y _ hy', gs_mul _ y _ hy', gs_unit _ y _ hy', gs_res _ y _ hy',
    gs_pull h.left ψ.left y (LB.wchart L (fun _ : Fin 1 => (snd T A).left) (fun _ => j 1))
      (chart_le_pull A L ψ m hm j hy')] at t1
  erw [gs_res _ y _ hy, gs_mul _ y _ hy, gs_unit _ y _ hy, gs_res _ y _ hy,
    gs_pull (𝟙 _) ψ'.left y (LB.wchart L (fun _ : Fin 1 => (snd T' A).left) (fun _ => j 1))
      (chart_le_pull A L ψ' m' hm' j hy), hs₁ _ y _ (chart_le_zero A L m' j hy), hα _ y j hy,
    hs _ y _ (chart_le_pull A L ψ' m' hm' j hy)]
  erw [eψ]
  exact t1
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
