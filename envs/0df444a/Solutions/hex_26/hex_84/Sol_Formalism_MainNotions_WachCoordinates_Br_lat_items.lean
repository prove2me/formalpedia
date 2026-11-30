-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.lat_items
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:52:50.434138+00:00
-- url     : https://prove2.me/submissions/a34d8af2-09f1-4534-b610-c42125057cd5

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_e0.hex_8d.Def_Lemmata_FirstBlockLemmaI_Imports
import Definitions.hex_0b.hex_aa.Def_Lemmata_GeneralBFactRightForm_Imports
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Theorems.hex_f4.hex_ab.Thm_Formalism_MainNotions_WachCoordinates_Br_delta_invariants_ring_and_module
import Theorems.hex_e5.hex_35.Thm_Formalism_MainNotions_WachCoordinates_Br_gamma_sub_one_in_coordinates
import Theorems.hex_c7.hex_b4.Thm_Formalism_MainNotions_WachCoordinates_Br_first_comparison_in_coordinates
import Theorems.hex_dd.hex_ef.Thm_Formalism_MainNotions_WachCoordinates_Br_free_uniform
import Theorems.hex_94.hex_f9.Thm_Formalism_MainNotions_WachCoordinates_Br_free_of
import Theorems.hex_7b.hex_4f.Thm_Formalism_MainNotions_WachCoordinates_Br_jumpsLet_of
import Theorems.hex_89.hex_8d.Thm_Formalism_MainNotions_WachCoordinates_Br_second_comparison_in_coordinates
import Theorems.hex_b4.hex_94.Thm_Formalism_MainNotions_WachCoordinates_Br_invX_of
import Theorems.hex_25.hex_43.Thm_Formalism_MainNotions_WachCoordinates_Br_invP_of
import Theorems.hex_86.hex_33.Thm_Formalism_MainNotions_WachCoordinates_Br_ltors_of
import Theorems.hex_1c.hex_95.Thm_Formalism_MainNotions_WachCoordinates_Br_pullback_free_of_comparison
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {I : BaseId W} {T : LocLat G Qp LL O}
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution [IsDomain O] (Q : LocalWachInputs W I) (hcrys : IsCrys PD T.ρ) {M h : ZMod n → ℕ}
    (hJ : ∀ i, JumpsAtE PD T W.emb i (Set.Icc (-(M i : ℤ)) (h i))) (C : Coord W I T) :
    (latOf C).P9 ∧ (∀ i m, M i ≤ m → (latOf C).P5M i m) ∧ (∀ i m, h i ≤ m → (latOf C).FrobeniusCobounded i m) ∧
      (∀ i, (latOf C).Free i) ∧ (∀ c k, (latOf C).PullFree c k) ∧ (latOf C).LTors ∧
      (latOf C).Inv PowerSeries.X ∧ ∀ s, (latOf C).Inv (I.Bs.p s) := by
  obtain ⟨hR, hmod⟩ := delta_invariants_ring_and_module Q.s_one Q.p_ne_two Q.unram (Q.P9 T hcrys)
  have h5 := Q.P5 T M h hcrys (jumpsLet_of hJ)
  have hM : ∀ i m, M i ≤ m → (latOf C).P5M i m := fun i m hm => first_comparison_in_coordinates Q.s_one hR h5 C i m hm
  have hh : ∀ i m, h i ≤ m → (latOf C).FrobeniusCobounded i m := fun i m hm =>
    second_comparison_in_coordinates Q.s_one hR Q.full Q.cardΔ hmod h5 C i m hm
  obtain ⟨r, hfree⟩ := free_uniform Q.inj Q.full hmod C
  exact ⟨gamma_sub_one_in_coordinates Q.s_one Q.p_ne_two hmod C, hM, hh, fun i => free_of Q.inj Q.full hmod C i,
    fun c k => pullback_free_of_comparison (latOf C) (p_ne_zero hR Q.tools I) hfree M h
      (fun i => hM i _ le_rfl) (fun i => hh i _ le_rfl) c k,
    ltors_of Q.p_ne_zero C, invX_of hR C, fun s => invP_of hR Q.tools C s⟩
end Formalism.MainNotions.WachCoordinates.Br
