-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.pullS_plane
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:21:40.005287+00:00
-- url     : https://prove2.me/submissions/2f2f5726-874e-4945-a66e-5b880bf33a86

import Definitions.hex_38.hex_6f.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieValG
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_fe.hex_0e.Def_Formalism_LocalToGlobal_CharacterGerms_GermLiftSelfSt
import Theorems.hex_e4.hex_e2.Thm_Formalism_L2_FormalSeriesBounds_VP_linPt_pl
import Theorems.hex_11.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_ptPl
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_a5.hex_8b.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_linPt
import Theorems.hex_f0.hex_57.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I0 : Orb → Type} [∀ o, Fintype (I0 o)]
open Formalism.L2.FormalSeriesBounds.VP
variable (Y : FBChart C V O dd) (p : ∀ o, SelfData Y d (I0 o)) {N n : ℕ} (pl : Fin N × Fin 2 ↪ Fin n)
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution (ρ : Fin N) (G : PS C 2 dd) :
    pullS Y p pl (ev (n := n) ![pt C dd (pl (ρ, 0)), pt C dd (pl (ρ, 1))] G) = rowOf ρ (pull2 Y p G) := by
  have hA : MvPowerSeries.HasSubst (fun q : Fin 2 × Fin dd =>
      (![pt C dd (pl (ρ, 0)), pt C dd (pl (ρ, 1))] : Fin 2 → Pt C n dd) q.1 q.2) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun q => cc_ptPl pl ρ q)
  have hL : MvPowerSeries.HasSubst (linPt Y (MS Y p pl)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun q => cc_linPt Y _ q)
  have hL2 : MvPowerSeries.HasSubst (linPt Y (uS Y p)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun q => cc_linPt Y _ q)
  have hR : MvPowerSeries.HasSubst (fun w : WVO (IS I0) =>
      (MvPowerSeries.X (ρ, w) : MvPowerSeries (Fin N × WVO (IS I0)) C)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun w => by simp)
  simp only [pullS, pull2, linPull, ev, rowOf]
  rw [MvPowerSeries.subst_comp_subst_apply hA hL, MvPowerSeries.subst_comp_subst_apply hL2 hR]
  congr 1
  funext ⟨c, i⟩
  have hc : (![pt C dd (pl (ρ, 0)), pt C dd (pl (ρ, 1))] : Fin 2 → Pt C n dd) c i =
      MvPowerSeries.X (pl (ρ, c), i) := by
    fin_cases c <;> rfl
  rw [hc, MvPowerSeries.subst_X hL, linPt_pl]
  rfl
end Formalism.L2.FormalSeriesBounds.VP
