-- Prove2me | solution 1 for GlobalTheory.TwSec.fsec_loc_mult
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:36:42.731041+00:00
-- url     : https://prove2.me/submissions/1ee26c4a-e8d1-48c1-b503-f3add2de6e19

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_34.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocallyIffAffineEtalePointCover
import Definitions.hex_43.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleToSheafifyLocallyBijectiveAndLift
import Definitions.hex_23.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistModuleFreeAndGeneratorSummand
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_00.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGenerated
import Theorems.hex_70.hex_7d.Thm_GlobalTheory_TwSec_res_twGen
import Theorems.hex_11.hex_bf.Thm_GlobalTheory_TwSec_fsec_single
import Theorems.hex_82.hex_20.Thm_GlobalTheory_TwSec_twGen_rel
import Theorems.hex_3e.hex_25.Thm_GlobalTheory_TwSec_loc_all
import Theorems.hex_83.hex_16.Thm_GlobalTheory_TwSec_loc_mono
import Theorems.hex_2b.hex_59.Thm_GlobalTheory_TwSec_loc_and
import Theorems.hex_a5.hex_4e.Thm_GlobalTheory_TwSec_res_add
import Theorems.hex_2d.hex_6d.Thm_GlobalTheory_TwSec_res_zero
import Theorems.hex_75.hex_c7.Thm_GlobalTheory_TwSec_res_nsmul
import Theorems.hex_ae.hex_2f.Thm_GlobalTheory_TwSec_fsec_zero
import Theorems.hex_90.hex_5d.Thm_GlobalTheory_TwSec_fsec_add
import Theorems.hex_36.hex_52.Thm_GlobalTheory_EtC_PrimLoc_loc_mono
import Theorems.hex_4d.hex_a7.Thm_GlobalTheory_EtC_loc_and
import Theorems.hex_49.hex_c6.Thm_GlobalTheory_EtC_loc_mono
import Theorems.hex_bb.hex_df.Thm_GlobalTheory_T_etaleLocal_primitiveRoot_and_roots_of_unity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.TwSec
namespace GlobalTheory.TwSec
theorem _root_.solution {q : ℕ} [NeZero q] (i : ℤ) {V : Scheme.{0}} (ζ : Prim q Γ(V, ⊤))
    (f : Prim q Γ(V, ⊤) →₀ ULift.{1} (ZMod q)) :
    Loc V fun W k => ∃ c : ℕ, Sec.res k (fsec q i f) = c • twGen i (ζ.map k.appTop.hom) := by
  induction f using Finsupp.induction_linear with
  | zero => exact loc_all fun W k => ⟨0, by rw [fsec_zero, res_zero, zero_smul]⟩
  | add f₁ f₂ h₁ h₂ =>
    refine loc_mono (loc_and h₁ h₂) fun W k h => ?_
    obtain ⟨⟨c₁, e₁⟩, ⟨c₂, e₂⟩⟩ := h
    exact ⟨c₁ + c₂, by rw [fsec_add, res_add, e₁, e₂, add_smul]⟩
  | single ξ b =>
    refine loc_mono ((GlobalTheory.T.etaleLocal_primitiveRoot_and_roots_of_unity q V).2.1 ζ ξ) fun W k h => ?_
    obtain ⟨a, ha⟩ := h
    refine ⟨b.down.val * ((a ^ i : (ZMod q)ˣ) : ZMod q).val, ?_⟩
    rw [fsec_single, res_nsmul, res_twGen, twGen_rel i (ζ.map k.appTop.hom) (ξ.map k.appTop.hom) a ha, smul_smul]
end GlobalTheory.TwSec
