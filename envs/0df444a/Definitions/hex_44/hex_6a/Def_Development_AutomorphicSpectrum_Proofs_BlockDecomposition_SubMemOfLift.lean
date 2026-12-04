-- Prove2me | Definitions.hex_44.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubMemOfLift
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubMemOfLift
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:17:16.606809+00:00
-- url     : https://prove2.me/theorems/446afa32-e412-5752-aaa8-f70efd7ef7f0
-- title:
--   Sub Mem Of Lift
-- statement:
--   Definitions and structural lemmas for Sub Mem Of Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubMemOfLift.lean

import Mathlib
import Definitions.hex_9d.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ResCoeff
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_4b.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubMemOfMk
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_a1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormCocycle
import Definitions.hex_09.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormAdd
import Definitions.hex_70.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormAction
import Definitions.hex_08.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormLocalOfFrame
import Definitions.hex_82.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationProperty
import Definitions.hex_57.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGood
import Definitions.hex_87.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartDividedPowersGradedConstant
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates
import Definitions.hex_7e.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChart
import Definitions.hex_c0.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftCocycleMem
import Theorems.hex_98.hex_3b.Thm_GlobalTheory_CompanionTheory_FibGr_ev_nat
import Theorems.hex_74.hex_10.Thm_GlobalTheory_CompanionTheory_FibGr_lft_spec
import Theorems.hex_7b.hex_bd.Thm_GlobalTheory_CompanionTheory_GrCech_res_res
import Theorems.hex_2b.hex_d1.Thm_GlobalTheory_CompanionTheory_GrForm_a_eq
import Theorems.hex_d7.hex_69.Thm_GlobalTheory_CompanionTheory_GrForm_ev_nat
import Theorems.hex_8d.hex_aa.Thm_GlobalTheory_CompanionTheory_GrForm_form_eq
import Theorems.hex_fe.hex_3e.Thm_GlobalTheory_CompanionTheory_GrForm_form_sub_mem
import Theorems.hex_b7.hex_80.Thm_GlobalTheory_CompanionTheory_GrForm_lft_spec
import Theorems.hex_af.hex_e9.Thm_GlobalTheory_CompanionTheory_GrForm_rep_add
import Theorems.hex_3e.hex_f5.Thm_GlobalTheory_CompanionTheory_GrForm_rep_congr
import Theorems.hex_72.hex_7f.Thm_GlobalTheory_CompanionTheory_GrForm_rep_neg
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_CompanionTheory_GrForm_sum_wz_sub
import Theorems.hex_f9.hex_e3.Thm_GlobalTheory_CompanionTheory_GrForm_wz_mem
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
namespace GlobalTheory.CompanionTheory.FibGr
open GlobalTheory.CompanionTheory.GrForm (wz wz_mem rep_add rep_neg sum_wz_sub rep_congr a_eq form_eq form_sub_mem)
open GlobalTheory.CompanionTheory.GrCech (mulMor mulT_congr mulMor_add mulMor_mul mulMor_smul res_res pull_mk)
variable {b : Base} {L : b.Fun} {Y : Scheme.{0}} {qY : Y ⟶ Spec (CommRingCat.of b.R)} (𝔭 : Pts L qY)
def evLift {Q : ObjectProperty (Thick L)} {W : Y.Opens} (_hQ : ∀ T, Q T → InY 𝔭 W T) (f : Γ(Y, W))
    (T : Q.FullSubcategory) : (sP Q).A.obj T := lft 𝔭 W T.obj f
theorem mk_evLift {Q : ObjectProperty (Thick L)} {W : Y.Opens} (hQ : ∀ T, Q T → InY 𝔭 W T) (f : Γ(Y, W))
    (T : Q.FullSubcategory) : Ideal.Quotient.mk T.obj.J (evLift 𝔭 hQ f T) = ev 𝔭 T.obj (hQ _ T.property) f :=
  lft_spec 𝔭 _ _ _
theorem sub_mem_of_mk {T : Thick L} {x y : T.B} (h : Ideal.Quotient.mk T.J x = Ideal.Quotient.mk T.J y) :
    x - y ∈ T.J := Ideal.Quotient.eq.1 h
theorem evLift_nat {Q : ObjectProperty (Thick L)} {W : Y.Opens} (hQ : ∀ T, Q T → InY 𝔭 W T) (f : Γ(Y, W))
    {T T' : Q.FullSubcategory} (φ : T ⟶ T') :
    evLift 𝔭 hQ f T' - ((sP Q).A.map φ).hom (evLift 𝔭 hQ f T) ∈ (sP Q).J.S T' := by
  refine sub_mem_of_mk (T := T'.obj) ?_
  rw [mk_evLift 𝔭, ev_nat 𝔭 φ.hom (hQ _ T.property) (hQ _ T'.property), ← mk_evLift 𝔭 hQ f T]
  rfl
def fAct {Q : ObjectProperty (Thick L)} (hF : IsFil (sP Q) (sFil Q)) {W : Y.Opens}
    (hQ : ∀ T, Q T → InY 𝔭 W T) (r : ℕ) (f : Γ(Y, W)) :
    HU (GF L r) Q r →ₗ[b.R] HU (GF L r) Q r :=
  (mulMor hF r (evLift 𝔭 hQ f) (evLift_nat 𝔭 hQ f)).pull r
section ThAct
variable {Q : ObjectProperty (Thick L)} (hF : IsFil (sP Q) (sFil Q)) {W : Y.Opens}
  (hQ : ∀ T, Q T → InY 𝔭 W T) (r : ℕ)
theorem fAct_add (f g : Γ(Y, W)) (c : HU (GF L r) Q r) :
    fAct 𝔭 hF hQ r (f + g) c = fAct 𝔭 hF hQ r f c + fAct 𝔭 hF hQ r g c := by
  refine mulMor_add hF r _ _ _ (fun T => sub_mem_of_mk (T := T.obj) ?_) r c
  rw [mk_evLift 𝔭, map_add (Ideal.Quotient.mk T.obj.J), mk_evLift 𝔭, mk_evLift 𝔭, map_add]
theorem fAct_mul (f g : Γ(Y, W)) (c : HU (GF L r) Q r) :
    fAct 𝔭 hF hQ r (f * g) c = fAct 𝔭 hF hQ r f (fAct 𝔭 hF hQ r g c) := by
  refine mulMor_mul hF r _ _ _ (fun T => sub_mem_of_mk (T := T.obj) ?_) r c
  rw [mk_evLift 𝔭, map_mul (Ideal.Quotient.mk T.obj.J), mk_evLift 𝔭, mk_evLift 𝔭, map_mul]
theorem fAct_one (c : HU (GF L r) Q r) : fAct 𝔭 hF hQ r 1 c = c := by
  refine (mulMor_smul hF r _ (1 : b.R) (fun T => sub_mem_of_mk (T := T.obj) ?_) r c).trans (one_smul _ _)
  rw [mk_evLift 𝔭, map_one, map_one (algebraMap b.R _)]
  exact (map_one _).symm
def fHom : Γ(Y, W) →+* AddMonoid.End (HU (GF L r) Q r) :=
  RingHom.mk' { toFun := fun f => (fAct 𝔭 hF hQ r f).toAddMonoidHom
                map_one' := AddMonoidHom.ext fun c => fAct_one 𝔭 hF hQ r c
                map_mul' := fun f g => AddMonoidHom.ext fun c => fAct_mul 𝔭 hF hQ r f g c }
    fun f g => AddMonoidHom.ext fun c => fAct_add 𝔭 hF hQ r f g c
end ThAct
def Free (W : Y.Opens) (P : ObjectProperty (Thick L)) (r : ℕ) {d : ℕ} (u : Fin d → ∀ T : Thick L, T.B) : Prop :=
  (∀ cl : HU (GF L r) P r, ∃ x, Rp 𝔭 (W := W) P u x cl) ∧ ∀ x : Idx r d → Γ(Y, W), Rp 𝔭 (W := W) P u x 0 → x = 0
section Forms
variable {W : Y.Opens} {d : ℕ} {t : Fin d → Γ(Y, W)} {u : Fin d → ∀ T : Thick L, T.B}
  {P : ObjectProperty (Thick L)} {r : ℕ}
end Forms
end GlobalTheory.CompanionTheory.FibGr
end


