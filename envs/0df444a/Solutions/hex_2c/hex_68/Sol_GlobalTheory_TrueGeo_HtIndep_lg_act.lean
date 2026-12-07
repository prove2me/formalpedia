-- Prove2me | solution 1 for GlobalTheory.TrueGeo.HtIndep.lg_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T18:57:42.08005+00:00
-- url     : https://prove2.me/submissions/6d3c3d60-c355-4791-81ed-e0349657a6df

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_fd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuativeExtensionPoint
import Definitions.hex_cf.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinitePlacesLgNeZero
import Definitions.hex_6b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtSpMapComp
import Theorems.hex_02.hex_08.Thm_GlobalTheory_TrueGeo_HtIndep_below_spMap_comp
import Theorems.hex_3d.hex_16.Thm_GlobalTheory_TrueGeo_HtIndep_valAt_spMap_comp
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_23.hex_8e.Thm_GlobalTheory_TrueGeo_exists_valuationRing_point
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.HtIndep
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
variable {C : CxSt F} {A : Adl C Y} {M : TrueGeo.Model Y} {L : HermLB M.p} {k : ℕ+}
  {cf : HeightOneSpectrum (𝓞 F) → ℝ}
namespace GlobalTheory.TrueGeo.HtIndep
theorem _root_.solution (hI : A.Induced M L k cf) {v : HeightOneSpectrum (𝓞 F)} (e e' : Ext v)
    (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (hg : ∀ x, e'.w x = e.w (g x)) (y : AlgPt Y) :
    A.lg v e (act g y) = A.lg v e' y := by
  obtain ⟨-, r, -, -, hfin⟩ := hI
  obtain ⟨yt, hyt, hU⟩ := exists_valuationRing_point F Y M v e' y
  have hx : yt (IsLocalRing.closedPoint e'.O) ∈ (⨆ i, L.B.U i : M.X.Opens) := by
    rw [L.isLB.cover]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  let gO : e'.O →+* e.O :=
    ((g : AlgebraicClosure F →+* AlgebraicClosure F).comp e'.O.subtype).codRestrict e.O.toSubring
      fun x => (e.mem_O _).2 (by
        have := (e'.mem_O _).1 x.2
        rw [hg] at this
        exact this)
  have hc : spMap e.O.subtype ≫ spMap gO =
      spMap (g : AlgebraicClosure F →+* AlgebraicClosure F) ≫ spMap e'.O.subtype := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl
  have hyt₂ : spMap e.O.subtype ≫ spMap gO ≫ yt = (act g y).1 ≫ M.j := by
    rw [← Category.assoc, hc, Category.assoc, hyt]
    exact (Category.assoc _ _ _).symm
  have h' := hfin v e' y yt (fun _ => i) hyt (hU _ hi).1
  have h := hfin v e (act g y) (spMap gO ≫ yt) (fun _ => i) hyt₂
    (fun x _ => (hU _ hi).1 (x := spMap gO x) trivial)
  have hb : below (act g y).1 = below y.1 := below_spMap_comp _ _
  have hv (u : Y.Fn) : e.w (valAt (act g y).1 u) = e'.w (valAt y.1 u) := by
    rw [hg]
    exact congrArg e.w (valAt_spMap_comp _ y.1 u)
  rw [hb, hv, ← h'] at h
  exact mul_left_cancel₀ (by exact_mod_cast k.ne_zero) h
end GlobalTheory.TrueGeo.HtIndep
