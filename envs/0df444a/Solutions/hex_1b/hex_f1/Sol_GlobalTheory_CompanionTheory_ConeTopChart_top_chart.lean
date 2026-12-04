-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeTopChart.top_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:13:31.794761+00:00
-- url     : https://prove2.me/submissions/5fc01117-19da-4ae8-ad52-ed0f45e12505

import Mathlib
import Definitions.hex_d9.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ZeroC
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_bd.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLocalFrameOfCoords
import Definitions.hex_4e.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedClassRepresentative
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
import Definitions.hex_2a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueTopGradedRep
import Theorems.hex_14.hex_17.Thm_GlobalTheory_CompanionTheory_ConeTopChart_rep_shift
import Theorems.hex_24.hex_e2.Thm_GlobalTheory_CompanionTheory_ConeTopChart_top_index_eq
import Theorems.hex_3b.hex_a8.Thm_GlobalTheory_CompanionTheory_ConeTopChart_key
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_7e.hex_1c.Thm_GlobalTheory_CompanionTheory_ConeLocal_exists_loc
import Theorems.hex_cb.hex_3f.Thm_GlobalTheory_CompanionTheory_ConeLocal_loc_coef
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_CompanionTheory_ConeLocal_rep_add
import Theorems.hex_67.hex_5b.Thm_GlobalTheory_CompanionTheory_ConeLocal_rep_congr
import Theorems.hex_b6.hex_fa.Thm_GlobalTheory_CompanionTheory_ConeLocal_rep_smul
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeTopChart
namespace GlobalTheory.CompanionTheory.ConeTopChart
theorem _root_.solution : CrystallineSemistableComparison.Pb.KH.LocGr → CrystallineSemistableComparison.Pb.KH.PolyTf → CrystallineSemistableComparison.Pb.KH.GrAff →
    ∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (n : ℕ)
    [SmoothOfRelativeDimension (n + 1) q] (s : ℕ), n + 1 < s → ∀ (V : X.Opens) (c : Coord q V (n + 1)) (y : HQ (KS q s {V}) ((n : ℤ) + 1) ((n : ℤ) + 1 + 1) (n + 1)),
    ∃! x : Γ(X, V), Rep (sFil (KS q s {V}) ((n : ℤ) + 1)) (sFil (KS q s {V}) ((n : ℤ) + 1 + 1)) (xdtC s V c.t x) (y) := by
  intro _ _ _ K _ _ X q n _ s hs V c y
  obtain ⟨E, ε, hL⟩ := GlobalTheory.CompanionTheory.ConeLocal.exists_loc q c s (by omega)
  let σ : ∀ T, E.D ⟶ T := fun T => (E.ne T).some
  have hr : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  obtain ⟨hex, huniq⟩ := GlobalTheory.CompanionTheory.ConeLocal.loc_coef q c.t s E ε hL σ (n + 1) ((n : ℤ) + 1) hr (by omega)
  have toForm : ∀ (x : Γ(X, V)) (z : HQ (KS q s {V}) ((n : ℤ) + 1) ((n : ℤ) + 1 + 1) (n + 1)),
      CrystallineSemistableComparison.Pb.Rep (sFil (KS q s {V}) ((n : ℤ) + 1)) (sFil (KS q s {V}) ((n : ℤ) + 1 + 1)) (E.form σ id (ε x)) z ↔
      CrystallineSemistableComparison.Pb.Rep (sFil (KS q s {V}) ((n : ℤ) + 1)) (sFil (KS q s {V}) ((n : ℤ) + 1 + 1)) (xdtC s V c.t x) z := by
    intro x z
    obtain ⟨G, hG, hGe⟩ := key hL σ x
    constructor
    · intro h
      exact rep_shift h G hG hGe
    · intro h
      refine rep_shift h (-G) (fun u => (Ideal.neg_mem_iff _).2 (hG u)) (fun u => ?_)
      have e : (show (sP (KS q s {V})).A.obj (u.obj (Fin.last (n + 1))) from CH.d _ n (-G) u) =
          -(show (sP (KS q s {V})).A.obj (u.obj (Fin.last (n + 1))) from CH.d _ n G u) := by
        rw [map_neg]
        rfl
      rw [e]
      convert (Ideal.neg_mem_iff _).2 (hGe u) using 1
      ring
  have uniqForm : ∀ (x x' : Γ(X, V)) (z : HQ (KS q s {V}) ((n : ℤ) + 1) ((n : ℤ) + 1 + 1) (n + 1)),
      CrystallineSemistableComparison.Pb.Rep (sFil (KS q s {V}) ((n : ℤ) + 1)) (sFil (KS q s {V}) ((n : ℤ) + 1 + 1)) (E.form σ id (ε x)) z →
      CrystallineSemistableComparison.Pb.Rep (sFil (KS q s {V}) ((n : ℤ) + 1)) (sFil (KS q s {V}) ((n : ℤ) + 1 + 1)) (E.form σ id (ε x')) z →
      x = x' := by
    intro x x' z h h'
    have h2 := rep_add h (rep_smul (-1 : K) h')
    have e0 : z + (-1 : K) • z = 0 := by rw [neg_one_smul, add_neg_cancel]
    rw [e0] at h2
    have h3 : CrystallineSemistableComparison.Pb.Rep (sFil (KS q s {V}) ((n : ℤ) + 1)) (sFil (KS q s {V}) ((n : ℤ) + 1 + 1))
        (fun u => ∑ I : Idx (n + 1) (n + 1), E.form σ I.1 (ε ((fun _ => x - x') I)) u) 0 := by
      refine rep_congr h2 fun u => ?_
      rw [Finset.sum_eq_single (J0 _) (fun I _ hI => absurd (top_index_eq I) hI) (by simp)]
      have e1 : E.form σ id (ε x) u + (-1 : K) • E.form σ id (ε x') u - E.form σ (J0 (n + 1)).1 (ε (x - x')) u = 0 := by
        change _ - E.form σ id (ε (x - x')) u = 0
        unfold Frame.form
        rw [map_sub, map_sub, neg_one_smul]
        ring
      rw [e1]
      exact zero_mem _
    have h4 := congrFun (huniq (fun _ => x - x') h3) (J0 _)
    exact sub_eq_zero.1 h4
  obtain ⟨y', hy'⟩ := hex y
  have h1 : CrystallineSemistableComparison.Pb.Rep (sFil (KS q s {V}) ((n : ℤ) + 1)) (sFil (KS q s {V}) ((n : ℤ) + 1 + 1))
      (E.form σ id (ε (y' (J0 _)))) y := by
    refine rep_congr hy' fun u => ?_
    rw [Finset.sum_eq_single (J0 _) (fun I _ hI => absurd (top_index_eq I) hI) (by simp)]
    change E.form σ id (ε (y' (J0 _))) u - E.form σ id (ε (y' (J0 _))) u ∈ _
    rw [sub_self]
    exact zero_mem _
  exact ⟨y' (J0 _), (toForm _ _).1 h1, fun x' hx' => uniqForm _ _ _ ((toForm _ _).2 hx') h1⟩
end GlobalTheory.CompanionTheory.ConeTopChart
