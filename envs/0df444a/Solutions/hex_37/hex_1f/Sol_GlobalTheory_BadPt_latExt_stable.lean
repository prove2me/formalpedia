-- Prove2me | solution 1 for GlobalTheory.BadPt.latExt_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:03:48.96849+00:00
-- url     : https://prove2.me/submissions/e2743747-90db-483b-9dc9-f31680a7138e

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_66.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisibleEndomorphismCommuteExtension
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_2c.hex_31.Thm_GlobalTheory_DeRham_IsKSValue_baseChange
import Theorems.hex_f9.hex_96.Thm_GlobalTheory_DeRham_IsLieImage_baseChange
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_FamSiegel_baseChange
import Theorems.hex_4d.hex_b7.Thm_GlobalTheory_FlagTan_IsDef_baseChange
import Theorems.hex_55.hex_08.Thm_GlobalTheory_FlagTan_IsJacOrd_baseChange
import Theorems.hex_bd.hex_4b.Thm_GlobalTheory_FlagTan_IsJacVal_baseChange
import Theorems.hex_88.hex_09.Thm_GlobalTheory_FlagTan_IsKS_baseChange
import Theorems.hex_6a.hex_0f.Thm_GlobalTheory_FlagTan_IsShift_baseChange
import Theorems.hex_56.hex_dd.Thm_GlobalTheory_FlagTan_IsTanFrame_baseChange
import Theorems.hex_28.hex_13.Thm_GlobalTheory_FlagTan_IsVert_baseChange
import Theorems.hex_83.hex_73.Thm_GlobalTheory_FlagTan_IsWedgeOrd_baseChange
import Theorems.hex_18.hex_95.Thm_GlobalTheory_FlagTan_IsWedgeVal_baseChange
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_c8.hex_04.Thm_GlobalTheory_HilbertSamuel_Data_IntegralBound_baseChange
import Theorems.hex_7f.hex_bd.Thm_GlobalTheory_HilbertSamuel_Geo_Positivity_baseChange
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_57.hex_89.Thm_GlobalTheory_IsSymplecticBasis_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_9f.hex_d9.Thm_GlobalTheory_PDivGroup_SemiHom_rig_naturality
import Theorems.hex_82.hex_51.Thm_GlobalTheory_PDivGroup_rigExtMap_comp
import Theorems.hex_fd.hex_91.Thm_GlobalTheory_PolSpread_GrpModel_baseChange
import Theorems.hex_61.hex_8a.Thm_GlobalTheory_PureType_IsHomFamily_baseChange
import Theorems.hex_9f.hex_9c.Thm_GlobalTheory_Raynaud_IsExtension_baseChange
import Theorems.hex_99.hex_68.Thm_GlobalTheory_Raynaud_IsFormalIso_baseChange
import Theorems.hex_2c.hex_d9.Thm_GlobalTheory_Reg_Reframe_baseChange
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_ZM_Coord_baseChange
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.TwoSeq GlobalTheory.AbDatum GlobalTheory.DeRham GlobalTheory.AbDual GlobalTheory.ConjSeq GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.BadPt
open GlobalTheory.Cris (dp0)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BadPt
namespace GlobalTheory.BadPt
theorem _root_.solution {p : ℕ} [Fact p.Prime] {R K : Type} [CommRing R] [CommRing K] [Algebra R K]
    {Δ : PDivGroup p R} {𝒜 : PDivGroup p K} [Module R 𝒜.RigExt] [IsScalarTower R K 𝒜.RigExt]
    (π : 𝒜 ⟶ Δ.baseChange K) (f : 𝒜 ⟶ 𝒜) (h : Δ ⟶ Δ) (e : f ≫ π = π ≫ PDivGroup.baseChangeMap K h) :
    ∀ x ∈ latExt π, rigExtMap f x ∈ latExt π := by
  rintro _ ⟨y, rfl⟩
  refine ⟨rigExtMap h y, ?_⟩
  have h1 := LinearMap.congr_fun (rigExtMap_comp f π) ((Δ.toBase K).rig y)
  have h2 := LinearMap.congr_fun (rigExtMap_comp π (PDivGroup.baseChangeMap K h)) ((Δ.toBase K).rig y)
  have h3 := (Δ.toBase K).rig_naturality (Δ.toBase K) h (PDivGroup.baseChangeMap K h) (fun _ _ => rfl) y
  rw [LinearMap.comp_apply] at h1 h2
  rw [← h1, e, h2, h3]
end GlobalTheory.BadPt
