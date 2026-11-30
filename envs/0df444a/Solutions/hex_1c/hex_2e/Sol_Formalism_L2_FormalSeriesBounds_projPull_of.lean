-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.projPull_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:18:03.314159+00:00
-- url     : https://prove2.me/submissions/ae5f807f-ca74-41e8-8f83-6d58287e3057

import Definitions.hex_dc.hex_7c.Def_Formalism_LocalToGlobal_CharacterGerms_ValueEquationOfProjectors
import Definitions.hex_51.hex_36.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieProj
import Definitions.hex_b4.hex_c2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieValBr
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_e3.hex_84.Thm_Formalism_L2_FormalSeriesBounds_VP_hs
import Theorems.hex_20.hex_56.Thm_Formalism_L2_FormalSeriesBounds_toAllS_expPt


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
  {Orb : Type} [Fintype Orb] {I : Orb → Fin 2 → Type} [∀ o g, Fintype (I o g)]
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (Y : FBChart C V O dd) (p : ∀ o, PairData Y d (I o)) (hE : EndoLogSt Y) (hK : KillSt Y p)
    (hP : ∀ o, ProjSt Y (p o)) : ProjPullSt Y p := by
  intro hs o g
  have h := hP o
  unfold ProjSt at h
  obtain ⟨e, h1, h2, hhom, -, hcomm, hfix, himg, -⟩ := h
  refine ⟨e g, h1 g, h2 g, fun i => ?_⟩

  set A : Fin dd → MvPowerSeries (WVO I) C := fun m =>
    ∑ w : WVO I, (p w.1).u w.2.1 w.2.2 m • (MvPowerSeries.X w : MvPowerSeries (WVO I) C) with hA
  have hAc : ∀ m, MvPowerSeries.constantCoeff (A m) = 0 := fun m => by simp [hA]

  have hlin : (fun m => ∑ j, MvPowerSeries.coeff (Finsupp.single ((0 : Fin 1), j) 1) (e g m) • A j) =
      zePart Y p (o, g) := by
    funext m
    simp only [hA, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    have hterm : ∀ w : WVO I, (∑ j, MvPowerSeries.coeff (Finsupp.single ((0 : Fin 1), j) 1) (e g m) *
        (p w.1).u w.2.1 w.2.2 j) = linAct (e g) ((p w.1).u w.2.1 w.2.2) m := fun w => rfl
    simp only [hterm]
    unfold zePart
    rw [Fintype.sum_sigma, Finset.sum_eq_single o]
    · rw [Fintype.sum_sigma, Finset.sum_eq_single g]
      · refine Finset.sum_congr rfl fun c _ => ?_
        dsimp only
        rw [hfix g c]
      · intro g' _ hg'
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [hK hs o g (e g) (h2 g) (hcomm g) (himg g) ⟨o, ⟨g', c⟩⟩ (by simp [hg'])]
        simp
      · simp
    · intro o' _ ho'
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [hK hs o g (e g) (h2 g) (hcomm g) (himg g) ⟨o', x⟩ (by simp [ho'])]
      simp
    · simp
  rw [toAllS_expPt, ← hlin, ← hE (e g) (h2 g) (hhom g) (WVO I) A hAc i]
  rfl
end Formalism.L2.FormalSeriesBounds
