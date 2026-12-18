-- Prove2me | solution 1 for GlobalTheory.ImageDescent.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T23:40:17.338936+00:00
-- url     : https://prove2.me/submissions/be88a542-0c02-42ce-88a1-ed9101edc9bf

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
import Theorems.hex_36.hex_49.Thm_GlobalTheory_ImageDescent_mono_of_injective_codimOne
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_85.hex_f1.Thm_GlobalTheory_T_exists_local_frames_family
import Theorems.hex_4a.hex_3f.Thm_GlobalTheory_T_exists_local_frames_of_epimorphism
import Theorems.hex_21.hex_b0.Thm_GlobalTheory_T_vector_bundle_of_minor_divisibility
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image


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
theorem _root_.solution : (∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B : GlobalTheory.Vert.Model O), GlobalTheory.IsNormalScheme B.X → ∀ (P : Pres B) (F : B.X.Modules) (u : P.mod ⟶ F), (∀ x : B.X, ringKrullDim (B.X.presheaf.stalk x) ≤ 1 → Function.Injective (stalkLinear u x)) → Mono u) ∧ (∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B : GlobalTheory.Vert.Model O), GlobalTheory.IsNormalScheme B.X → ∀ (n : ℕ) (r m : Fin n → ℕ) (E F : Fin n → B.X.Modules) (u : ∀ i, F i ⟶ E i), (∀ i, GlobalTheory.VB.IsVB (E i) (r i) ∧ GlobalTheory.VB.IsVB (F i) (m i) ∧ Epi (B.genRes.map (u i))) → ∃ (B' : GlobalTheory.Vert.Model O) (f : GlobalTheory.Vert.Model.Hom B' B), GlobalTheory.IsNormalScheme B'.X ∧ f.relDim = 0 ∧ ∀ i, GlobalTheory.VB.IsVB (Limits.image ((Scheme.Modules.pullback f.f).map (u i))) (r i)) := by
  refine ⟨mono_of_injective_codimOne, ?_⟩
  intro O _ _ _ p _ _ _ B hB n r m E F u hu
  obtain ⟨B', f, hn, hd, H⟩ := GlobalTheory.T.exists_local_frames_family O B hB n r m E F u fun i x =>
    GlobalTheory.T.exists_local_frames_of_epimorphism O B (r i) (m i) (E i) (F i) (u i) (hu i).1 (hu i).2.1 (hu i).2.2 x
  exact ⟨B', f, hn, hd, fun i => GlobalTheory.T.vector_bundle_of_minor_divisibility B'.X _ _ _ (r i) (m i) (H i)⟩
end GlobalTheory.ImageDescent
