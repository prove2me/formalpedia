-- Prove2me | solution 1 for GlobalTheory.ImageDescent.mono_of_injective_codimOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-17T23:21:39.800486+00:00
-- url     : https://prove2.me/submissions/24b6350b-47e5-465c-bfa2-1534d1829db8

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_1d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonoOfNoEmbOfInjectiveGenSpecial
import Definitions.hex_04.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelGenericSpecialDvrStatement
import Definitions.hex_89.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelFrobeniusNoEmbedding
import Definitions.hex_76.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleOfMinorDivisibilityStatement
import Definitions.hex_04.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalFramesOfEpimorphismStatement
import Definitions.hex_e0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalFramesFamilyStatement
import Definitions.hex_ed.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonoOfInjectiveCodimOne
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b3.hex_b9.Thm_GlobalTheory_FrobFilt_mono_of_noEmb_of_injective_genSpecial
import Theorems.hex_fe.hex_f8.Thm_GlobalTheory_FrobFilt_noEmb_pres
import Theorems.hex_5e.hex_44.Thm_GlobalTheory_NormIntegers_ringKrullDim_eq_one
import Theorems.hex_a2.hex_57.Thm_GlobalTheory_ProperCurve_ringKrullDim_eq_one
import Theorems.hex_cf.hex_eb.Thm_GlobalTheory_T_normal_model_generic_special_dvr
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.PerfdLat GlobalTheory.Published
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ImageDescent
namespace GlobalTheory.ImageDescent
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B : GlobalTheory.Vert.Model O), GlobalTheory.IsNormalScheme B.X → ∀ (P : Pres B) (F : B.X.Modules) (u : P.mod ⟶ F), (∀ x : B.X, ringKrullDim (B.X.presheaf.stalk x) ≤ 1 → Function.Injective (stalkLinear u x)) → Mono u := by
  intro O _ _ _ p _ _ _ B hB P F u h
  refine GlobalTheory.FrobFilt.mono_of_noEmb_of_injective_genSpecial O B P.mod F u
    (GlobalTheory.FrobFilt.noEmb_pres hB P) fun η hη => h η ?_
  haveI := GlobalTheory.T.normal_model_generic_special_dvr O B hB η hη
  rw [IsDiscreteValuationRing.ringKrullDim_eq_one]
end GlobalTheory.ImageDescent
