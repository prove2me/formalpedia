-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LevC.yM_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:55:14.087133+00:00
-- url     : https://prove2.me/submissions/3f74745d-865b-4ce3-9507-bf5a437cf380

import Definitions.hex_81.hex_56.Def_Formalism_SharpRestriction_LevelLetterCocycles_HorTrUnique
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_HorTrExists
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_b7.hex_0c.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_hs_le_h
import Theorems.hex_8c.hex_04.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_pk_eq_ps
import Theorems.hex_10.hex_e1.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_two_h_lt
import Theorems.hex_f6.hex_7d.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers_ps_mem_A__f9d601f1e702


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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
open Formalism.MainNotions.ArcLiftingSetup
variable [IsDomain O]
namespace Formalism.MainNotions.UnusedSlot80.LevC
theorem _root_.solution (hTr : Formalism.MainNotions.LiftingTheory.coreTr W) (hCA : Formalism.MainNotions.LiftingTheory.CaseA W) (hπ : W.π₀ ∈ W.AΔ) (h5p : 5 ≤ PD.p)
    (A : ArcP n) (hA : A.OK) (a : ZMod n) (e : ℕ) :
    ∃ ν ∈ W.AΔ, ((W.φA ^ e) W.π₀) ^ A.M PD.p = W.π₀ * abelian₂ W A a e ^ 2 * ν := by
  obtain ⟨u, hu, u', -, -, hT⟩ := (hTr hCA).2.1 e (A.M PD.p)
  have hlt := Formalism.MainNotions.UnusedSlot80.ArcC.two_h_lt A h5p
  have hM : 1 ≤ A.M PD.p := by unfold ArcP.M; exact Nat.le_add_left 1 _
  have hle : ∀ s, 2 * A.Hs a e s ≤ (PD.p - 1) * A.M PD.p := fun s => by
    have := Formalism.MainNotions.UnusedSlot80.ArcC.hs_le_h A hA a e s; omega
  refine ⟨u * W.π₀ ^ (A.M PD.p - 1) * ∏ s ∈ Finset.range e, ps W s ^ ((PD.p - 1) * A.M PD.p - 2 * A.Hs a e s),
    W.AΔ.mul_mem (W.AΔ.mul_mem hu (W.AΔ.pow_mem hπ _)) (W.AΔ.prod_mem fun s _ =>
      W.AΔ.pow_mem (Formalism.MainNotions.UnusedSlot80.PhiPowers.ps_mem_AΔ W hπ s) _), ?_⟩
  rw [hT]
  have e1 : W.π₀ ^ A.M PD.p = W.π₀ * W.π₀ ^ (A.M PD.p - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hM]
  have e2 : ∏ k ∈ Finset.range e, Formalism.MainNotions.LiftingTheory.pk W k ^ ((PD.p - 1) * A.M PD.p) =
      abelian₂ W A a e ^ 2 * ∏ s ∈ Finset.range e, ps W s ^ ((PD.p - 1) * A.M PD.p - 2 * A.Hs a e s) := by
    unfold abelian₂
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [Formalism.MainNotions.UnusedSlot80.ArcC.pk_eq_ps, ← pow_mul, ← pow_add]
    congr 1
    have := hle s
    omega
  rw [e1, e2]
  ring
end Formalism.MainNotions.UnusedSlot80.LevC
