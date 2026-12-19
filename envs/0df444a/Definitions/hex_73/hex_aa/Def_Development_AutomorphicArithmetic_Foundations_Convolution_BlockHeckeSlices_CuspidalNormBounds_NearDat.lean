-- Prove2me | Definitions.hex_73.hex_aa.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_NearDat
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_NearDat
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T00:59:39.17825+00:00
-- url     : https://prove2.me/theorems/73aa1460-2db5-58ed-86a6-85aabdb9a6cd
-- title:
--   Near Dat
-- statement:
--   Definitions and structural lemmas for Near Dat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/CuspidalNormBounds/NearDat.lean

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_74.hex_55.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_NearBlo
import Definitions.hex_50.hex_fe.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_ResTyp
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField UpperTheory.ConvolutionTheory.BW
noncomputable section
section
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {S : Set (Pl E)}
abbrev Pt (E : Type) [Field E] [NumberField E] (n : ℕ) : Type :=
  ((E →+* ℂ) × Fin n → ℂ) × (Pl E → Multiset ℂ)
open Classical in
def inv {n : ℕ} (d : Dat S n) : ℕ × Set (Pt E n) :=
  (d.len, Set.range fun z => (d.ptL z, fun w => if w ∈ S then 0 else d.ptS z w))
def glue (r s : ℕ) (p : ((E →+* ℂ) → Fin r → ℂ) × (Pl E → Multiset ℂˣ)) (x : ℕ × Set (Pt E s)) :
    ℕ × Set (Pt E (r + s)) :=
  (x.1 + 1, {y | ∃ z : ℂ, ∃ q ∈ x.2, y = (fun a => Fin.addCases (fun i => p.1 a.1 i + z) (fun i => q.1 (a.1, i)) a.2,
    fun w => ((p.2 w).map fun b : ℂˣ => (b : ℂ) * ((Formalism.UG.qV E w : ℕ) : ℂ) ^ (-z)) + q.2 w)})
end


