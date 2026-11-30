-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.ArcC.arc_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:46:37.419388+00:00
-- url     : https://prove2.me/submissions/20b0f071-2ee4-4c1f-ab8b-dbbcff73fab4

import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_c4.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrame
import Theorems.hex_95.hex_8e.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ArcC_lam_mem_A__201674a60459
import Theorems.hex_1b.hex_aa.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_lam_phi_mem
import Theorems.hex_ef.hex_12.Thm_Formalism_MainNotions_UnusedSlot80_PhiPowers_jumpsLet_of_win
import Theorems.hex_7f.hex_b7.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers_smul_mem_N__d009a2eea2f9
import Theorems.hex_4e.hex_73.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW_smul_mem_N__dcd61c9ecbaa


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
      (fun _ => Polynomial.X + Polynomial.C ((PD.p : ℕ) : O)))
    (h5 : ∀ (T : LocLat G Qp LL O) (M h : ZMod n → ℕ), IsCrys PD T.ρ →
      Formalism.MainNotions.DeltaInvariantLattices.JumpsLet W T M h → Formalism.MainNotions.DeltaInvariantLattices.p5 W T M h)
    (A : Formalism.MainNotions.ArcLiftingSetup.ArcP n) (hA : A.OK) (c' : ZMod n) (hc' : c' ∈ A.cuts) (e : ℕ)
    (T : LocLat G Qp LL O) (hT : Formalism.MainNotions.ArcLiftingSetup.Win W A T) :
    ∀ y ∈ Formalism.MainNotions.ArcLiftingSetup.Pp W T c' e,
      Formalism.MainNotions.ArcLiftingSetup.InFNc W T (c' + (e : ZMod n)) 1 (Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e • y) := by
  set P : LetA O n := Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c' + (e : ZMod n)) e with hPdef
  have h5T := h5 T _ _ hT.1 (jumpsLet_of_win W A hA T hT)
  have hP : P ∈ W.AΔ := lam_mem_AΔ W hR.1 A _ e
  let S : AddSubgroup (W.DD T) :=
    { carrier := {y | P • y ∈ W.NΔ T ∧ (letE (c' + (e : ZMod n)) : LetA O n) • (P • y) = P • y}
      add_mem' := fun {a b} ha hb => ⟨by rw [smul_add]; exact (W.NΔ T).add_mem ha.1 hb.1,
        by rw [smul_add, smul_add, ha.2, hb.2]⟩
      zero_mem' := ⟨by rw [smul_zero]; exact (W.NΔ T).zero_mem, by rw [smul_zero, smul_zero]⟩
      neg_mem' := fun {a} ha => ⟨by rw [smul_neg]; exact (W.NΔ T).neg_mem ha.1,
        by rw [smul_neg, smul_neg, ha.2]⟩ }
  have hgen : {z | ∃ a ∈ W.AΔ, ∃ x, Formalism.MainNotions.LiftingTheory.InNΔi W T c' x ∧ z = a • ((W.φD T) ^ e) x} ⊆
      (S : Set (W.DD T)) := by
    rintro z ⟨a, ha, x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := lam_phi_mem W hs hR T A hA h5T c' hc' e x hx
    refine ⟨?_, ?_⟩
    · rw [smul_comm]; exact smul_mem_NΔ W T ha h1
    · rw [smul_comm P a, smul_comm _ a, h2]
  intro y hy
  obtain ⟨hy1, hy2⟩ := (AddSubgroup.closure_le S).2 hgen hy
  exact ⟨P • y, hy1, hy2, (one_smul _ _).symm⟩
end Formalism.MainNotions.UnusedSlot80.ArcC
