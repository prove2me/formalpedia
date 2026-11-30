-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA.kill_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:47:24.302243+00:00
-- url     : https://prove2.me/submissions/1e14e8a8-7aff-4d35-9a5e-655494a59121

import Definitions.hex_29.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmBoundsBOfAdm
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_7c.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_InvSubOneSqLeInv
import Definitions.hex_e3.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LenTLeThree
import Theorems.hex_ad.hex_6e.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_SetupA_tsum_three
import Theorems.hex_74.hex_d2.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_SetupA_rr_le
import Theorems.hex_5a.hex_26.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_SetupA_hmax_le
import Theorems.hex_59.hex_16.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_SetupA_kills__mono_f93be8b6e9e6
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA
theorem _root_.solution [NeZero n] (W : LocWach PD LL O v n) (hcase : Formalism.MainNotions.LiftingTheory.CaseA W) (CR : ℝ)
    (hWR : Formalism.MainNotions.LiftingTheory.coreWR W CR) {T T' : LocLat G Qp LL O} (Φ : LatHom T.L T'.L)
    (hS : Formalism.MainNotions.LiftingTheory.Sur W Φ) (Mi hi : ZMod n → ℕ) (hJ : Formalism.MainNotions.LiftingTheory.JumpsLet W T Mi hi)
    (hl : 11 ≤ PD.p) (h w S η : ℕ) (hη : η + 1 ≤ h) (hH : ∀ i, Mi i + hi i ≤ h + η) (c : ZMod n)
    (hc : Mi (c + 1) + hi (c + 1) ≤ w + S + η) :
    Formalism.MainNotions.LiftingTheory.KillsΔ W Φ c (Formalism.MainNotions.LiftingTheory.lp W ⌊rrB PD.p h w S η⌋₊) := by
  obtain ⟨hs, -, hr, hk, -⟩ := hWR hcase T T' Φ Mi hi hS hJ c
  have hl' : (11:ℝ) ≤ (PD.p:ℝ) := by exact_mod_cast hl
  have hHm : Formalism.MainNotions.LiftingTheory.Hmax n Mi hi ≤ h + η := by
    unfold Formalism.MainNotions.LiftingTheory.Hmax
    exact Finset.sup_le (fun k _ => hH _)
  have hcc : ((Formalism.MainNotions.LiftingTheory.cH PD.p (Formalism.MainNotions.LiftingTheory.Hmax n Mi hi) : ℕ) : ℝ) =
      ((cW PD.p (Formalism.MainNotions.LiftingTheory.Hmax n Mi hi) : ℕ) : ℝ) := rfl
  have hfa : ∀ a : ℕ, (((Mi (c + ((a + 1 : ℕ) : ZMod n)) + hi (c + ((a + 1 : ℕ) : ZMod n)) : ℕ) : ℝ) +
      (Formalism.MainNotions.LiftingTheory.cH PD.p (Formalism.MainNotions.LiftingTheory.Hmax n Mi hi) : ℝ) + 3) ≤
      (Formalism.MainNotions.LiftingTheory.Hmax n Mi hi : ℝ) + (Formalism.MainNotions.LiftingTheory.cH PD.p (Formalism.MainNotions.LiftingTheory.Hmax n Mi hi) : ℝ) + 3 := by
    intro a
    have h' : ((Mi (c + ((a + 1 : ℕ) : ZMod n)) + hi (c + ((a + 1 : ℕ) : ZMod n)) : ℕ) : ℝ) ≤
        (Formalism.MainNotions.LiftingTheory.Hmax n Mi hi : ℝ) := by exact_mod_cast hmax_le Mi hi _
    linarith
  have h0 : (((Mi (c + ((0 + 1 : ℕ) : ZMod n)) + hi (c + ((0 + 1 : ℕ) : ZMod n)) : ℕ) : ℝ) +
      (Formalism.MainNotions.LiftingTheory.cH PD.p (Formalism.MainNotions.LiftingTheory.Hmax n Mi hi) : ℝ) + 3) ≤
      ((Mi (c + 1) + hi (c + 1) : ℕ) : ℝ) + (Formalism.MainNotions.LiftingTheory.cH PD.p (Formalism.MainNotions.LiftingTheory.Hmax n Mi hi) : ℝ) + 3 := by
    have e0 : c + ((0 + 1 : ℕ) : ZMod n) = c + 1 := by push_cast; ring
    rw [e0]
  have hsum := tsum_three PD.p hl
    (fun a : ℕ => (((Mi (c + ((a + 1 : ℕ) : ZMod n)) + hi (c + ((a + 1 : ℕ) : ZMod n)) : ℕ) : ℝ) +
      (Formalism.MainNotions.LiftingTheory.cH PD.p (Formalism.MainNotions.LiftingTheory.Hmax n Mi hi) : ℝ) + 3))
    (((Mi (c + 1) + hi (c + 1) : ℕ) : ℝ) + (Formalism.MainNotions.LiftingTheory.cH PD.p (Formalism.MainNotions.LiftingTheory.Hmax n Mi hi) : ℝ) + 3)
    ((Formalism.MainNotions.LiftingTheory.Hmax n Mi hi : ℝ) + (Formalism.MainNotions.LiftingTheory.cH PD.p (Formalism.MainNotions.LiftingTheory.Hmax n Mi hi) : ℝ) + 3)
    ((Formalism.MainNotions.LiftingTheory.Hmax n Mi hi : ℝ) + (Formalism.MainNotions.LiftingTheory.cH PD.p (Formalism.MainNotions.LiftingTheory.Hmax n Mi hi) : ℝ) + 3)
    (fun a => by positivity) h0 (hfa 1) (fun a _ => hfa a)
  beta_reduce at hsum
  have hs2 := le_trans hs hsum
  have hdiv : ((Formalism.MainNotions.LiftingTheory.Hmax n Mi hi : ℝ) + (Formalism.MainNotions.LiftingTheory.cH PD.p (Formalism.MainNotions.LiftingTheory.Hmax n Mi hi) : ℝ) + 3) /
        ((PD.p : ℝ) - 1) +
      ((Formalism.MainNotions.LiftingTheory.Hmax n Mi hi : ℝ) + (Formalism.MainNotions.LiftingTheory.cH PD.p (Formalism.MainNotions.LiftingTheory.Hmax n Mi hi) : ℝ) + 3) /
        (((PD.p : ℝ) - 1) * ((PD.p : ℝ) - 2)) =
      ((Formalism.MainNotions.LiftingTheory.Hmax n Mi hi : ℝ) + (Formalism.MainNotions.LiftingTheory.cH PD.p (Formalism.MainNotions.LiftingTheory.Hmax n Mi hi) : ℝ) + 3) /
        ((PD.p : ℝ) - 2) := by
    have h1' : (PD.p : ℝ) - 1 ≠ 0 := by linarith
    have h2' : (PD.p : ℝ) - 2 ≠ 0 := by linarith
    field_simp <;> ring
  have hr' := hr
  rw [hcc] at hr'
  obtain ⟨key, -⟩ := rr_le PD.p hl h w S η (Formalism.MainNotions.LiftingTheory.Hmax n Mi hi) (Mi (c + 1) + hi (c + 1))
    hη hHm hc _ _ (by rw [← hcc]; linarith) hr'
  apply killsΔ_mono W Φ c _ hk
  apply Nat.le_floor
  unfold rrB
  exact key
end Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA
