-- Prove2me | solution 1 for GlobalTheory.ArcSpecialise.pmaps_of_genRel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:25:53.802422+00:00
-- url     : https://prove2.me/submissions/233b74ea-01b8-4c93-b2b2-abe58ed16a16

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_d6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullFOfGenRel
import Theorems.hex_70.hex_c5.Thm_GlobalTheory_ArcSpecialise_pmaps_of_val
import Theorems.hex_03.hex_0c.Thm_GlobalTheory_ArcPull_exists_down_om
import Theorems.hex_be.hex_e1.Thm_GlobalTheory_ArcPull_mul_push
import Theorems.hex_dd.hex_ae.Thm_GlobalTheory_ArcPull_pmaps_om
import Theorems.hex_8d.hex_cc.Thm_GlobalTheory_ArcTransport_cub_push
import Theorems.hex_28.hex_d8.Thm_GlobalTheory_ArcTransport_genRel_val
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_32.hex_90.Thm_P2M_GlobalTheory_ArcTransport_exists_good__b067f9275064
import Theorems.hex_d1.hex_e3.Thm_P2M_GlobalTheory_DegPull_exists_good__8835be56d0ec
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_e5.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcSpecialise
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArcPull (om pmaps_om exists_down_om mul_push)
open GlobalTheory.ArcTransport (unitStk genRel_val cub_push GtRel)
open scoped CategoryTheory.Obj
variable {X X' X'' Y Y' Z : Scheme.{0}} {L : LB X} {L' : LB X'} {L'' : LB X''} {Φ : X' ⟶ X} {Ψ : X'' ⟶ X'}
  {K : Type} [Fintype K]
variable {F : Type} [Field F]
namespace GlobalTheory.ArcSpecialise
theorem _root_.solution {w : LB.Iso L' (L.pull Φ)} {wD : LB.Iso L'' (L'.pull Ψ)} {w' : LB.Iso L'' (L.pull (Ψ ≫ Φ))}
    (T : Tri w wD w') (hw : PGen w) (hwD : PGen wD) (hL : L.IsLB) (hL' : L'.IsLB) (hL'' : L''.IsLB)
    {φ : K → (Y ⟶ X')} {pt₀ : K → (Sp F ⟶ X)} {pt : K → (Sp F ⟶ X'')} {ε : K → ℤ}
    {s : LB.Gen (LB.LinComb L' φ ε)} {t₀ : LB.Gen (LB.LinComb L pt₀ ε)} {t : LB.Gen (LB.LinComb L'' pt ε)}
    (hs : s.IsGen) (ht₀ : t₀.IsGen) (ht : t.IsGen) (π : Sp F ⟶ Y) (hπ : ∀ k, pt k ≫ Ψ = π ≫ φ k) (x : Fˣ)
    (H : ∀ (y : Sp F) J J', Good L y J → Good L' y J' →
      unitStk y x * vS t₀ y J = (∏ k, om w y J J' (π ≫ φ k) ^ ε k) * val s π y J')
    (H' : GenRel w' t t₀ (x : F)) : PMaps wD pt φ ε t s π := by
  refine pmaps_of_val hwD hL' hL'' hπ ht hs fun y J' J'' hJ' hJ'' => ?_
  obtain ⟨J, hJ⟩ := DegPull.exists_good' hL y
  have a := ((genRel_val (T.pgen_comp hL' hw hwD) hL hL'' ht ht₀ x).1 H').2 y J J'' hJ hJ''
  have b : ∀ k, Geo.Tor.gw w' (pt k) y (J (pt k ≫ Ψ ≫ Φ)) (J'' (pt k)) =
      om w y J J' (π ≫ φ k) * om wD y J' J'' (pt k) := fun k => by
    rw [← hπ k, om, om, Category.assoc]
    exact T _ (pt k) y _ _ _ (hJ (pt k ≫ Ψ ≫ Φ)) (hJ' (pt k ≫ Ψ)) (hJ'' (pt k))
  simp only [b, mul_zpow, Finset.prod_mul_distrib] at a
  rw [H y J J' hJ hJ', _root_.mul_assoc] at a
  exact (mul_left_cancel a).symm
end GlobalTheory.ArcSpecialise
