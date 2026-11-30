-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.ArcC.lam_phi_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:38:40.033155+00:00
-- url     : https://prove2.me/submissions/062cc2f3-da2b-4f54-b84c-67480619dbd8

import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_c4.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrame
import Theorems.hex_3f.hex_50.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_chainE
import Theorems.hex_89.hex_8f.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_hs_ge
import Theorems.hex_36.hex_68.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_prod_q_eqE
import Theorems.hex_95.hex_8e.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ArcC_lam_mem_A__201674a60459
import Theorems.hex_78.hex_7d.Thm_Formalism_MainNotions_WachCoordinates_Br_letE_mul_self
import Theorems.hex_5b.hex_6c.Thm_P2M_Formalism_MainNotions_ArcLiftingSetup__D_smulA_308cfdd6df7d
import Theorems.hex_68.hex_40.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__D_pow___2514f0850fd6
import Theorems.hex_7b.hex_23.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__D_pow_letter_b4da422a7ba6
import Theorems.hex_ba.hex_b3.Thm_P2M_Formalism_MainNotions_WachCoordinates__D_smulA_f04494b12ada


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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.ArcC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.PhiPowers
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.ArcC
theorem _root_.solution (hs : W.s = 1) (hR : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations W 1 (PD.p - 1) W.π₀
      (fun _ => Polynomial.X + Polynomial.C ((PD.p : ℕ) : O))) (T : LocLat G Qp LL O)
    (A : Formalism.MainNotions.ArcLiftingSetup.ArcP n) (hA : A.OK)
    (h5 : Formalism.MainNotions.DeltaInvariantLattices.p5 W T (fun i => Mw A.G₀ A.S A.η (A.ty i)) (fun i => Hw A.G₀ A.S A.η (A.ty i)))
    (c' : ZMod n) (hc' : c' ∈ A.cuts) (e : ℕ) (x : W.DD T) (hx : Formalism.MainNotions.LiftingTheory.InNΔi W T c' x) :
    Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e • ((W.φD T) ^ e) x ∈ W.NΔ T ∧
      (letE (c' + (e : ZMod n)) : LetA O n) •
        (Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e • ((W.φD T) ^ e) x) =
        Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e • ((W.φD T) ^ e) x := by
  obtain ⟨⟨hxN, hxΔ⟩, ⟨y, hyN, hyx⟩⟩ := hx
  have hxc : (letE c' : LetA O n) • x = x := by
    rw [← hyx, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, letE_mul_self]
  set a : ZMod n := c' + (e : ZMod n)
  have h1 := chainE W hs T h5 c' (fun m => A.Hs a e (e - m)) e
    (fun m hm1 hme => hs_ge A hA c' hc' e m hm1 hme) x hxN hxc e le_rfl
  have he : ∏ s ∈ Finset.range e, ((W.φA ^ s) W.q) ^ (A.Hs a e (e - (e - s))) =
      ∏ s ∈ Finset.range e, ((W.φA ^ s) W.q) ^ (A.Hs a e s) :=
    Finset.prod_congr rfl fun s hs' => by
      rw [Nat.sub_sub_self (Finset.mem_range.1 hs').le]
  rw [he] at h1
  obtain ⟨u, hu, hue⟩ := prod_q_eqE W hR e (fun s => A.Hs a e s)
  rw [hue, mul_smul] at h1
  have hN : Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A a e • ((W.φD T) ^ e) x ∈ W.N T := by
    obtain ⟨u', hu'⟩ := hu.exists_left_inv
    have := (W.N T).smul_mem u' h1
    rwa [smul_smul, hu', one_smul] at this
  have hP := lam_mem_AΔ W hR.1 A a e
  refine ⟨⟨hN, fun δ hδ => ?_⟩, ?_⟩
  · rw [γD_smulA, hP δ hδ, φD_pow_Δ W T hxΔ e δ hδ]
  · rw [smul_comm, φD_pow_letter W T c' x hxc e]
end Formalism.MainNotions.UnusedSlot80.ArcC
