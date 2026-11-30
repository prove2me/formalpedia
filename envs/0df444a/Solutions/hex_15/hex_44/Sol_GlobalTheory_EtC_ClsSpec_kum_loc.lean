-- Prove2me | solution 1 for GlobalTheory.EtC.ClsSpec.kum_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:11:42.903142+00:00
-- url     : https://prove2.me/submissions/6bc4308b-98b2-4a39-aa02-2e0b9aa6f2a2

import Mathlib
import Definitions.hex_36.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullHlComp
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRulesStatement
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_ef.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNaturalStatement
import Definitions.hex_9d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexDifferentialValuesStatement
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleCocycleFirstChernClassTateTwist
import Theorems.hex_48.hex_ba.Thm_GlobalTheory_EtC_ClsSpec_smap_nsmul
import Theorems.hex_3b.hex_1d.Thm_GlobalTheory_EtC_ClsSpec_loc_mono
import Theorems.hex_77.hex_99.Thm_GlobalTheory_EtC_ClsSpec_loc_trans
import Theorems.hex_3b.hex_e7.Thm_GlobalTheory_EtC_ClsSpec_d_resGen
import Theorems.hex_1c.hex_e7.Thm_GlobalTheory_EtC_ClsSpec_umap_comp
import Theorems.hex_4b.hex_70.Thm_GlobalTheory_EtC_ClsSpec_kum_pow
import Theorems.hex_36.hex_52.Thm_GlobalTheory_EtC_PrimLoc_loc_mono
import Theorems.hex_49.hex_c6.Thm_GlobalTheory_EtC_loc_mono
import Theorems.hex_e6.hex_db.Thm_GlobalTheory_EtC_loc_trans
import Theorems.hex_bb.hex_df.Thm_GlobalTheory_T_etaleLocal_primitiveRoot_and_roots_of_unity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC
open GlobalTheory.EtC.ClsSpec
variable {R : Type} [CommRing R]
variable {q : ℕ} {t : ∀ U : Scheme.{0}, (Γ(U, ⊤))ˣ → Sec ((res _ (tw q 1)).X 0) U}
namespace GlobalTheory.EtC.ClsSpec
theorem _root_.solution [NeZero q] (ht : IsKum q t) {U : Scheme.{0}} (hU : IsUnit (q : Γ(U, ⊤))) {v w : (Γ(U, ⊤))ˣ} (h : v ^ q = w ^ q) :
    Loc U fun V g => ∃ r : Sec ((res _ (tw q 1)).X 0) V, Sec.map ((res _ (tw q 1)).d 0 1) r = 0 ∧
      ∀ z : (Γ(V, ⊤))ˣ, t V (umap g w * z) = t V (umap g v * z) + r := by
  refine loc_trans (loc_mono ((GlobalTheory.T.etaleLocal_primitiveRoot_and_roots_of_unity q U).1 hU) fun V g ⟨ζ⟩ => ?_)
  have hx : ((umap g (w * v⁻¹) : (Γ(V, ⊤))ˣ) : Γ(V, ⊤)) ^ q = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, mul_pow, inv_pow, h, mul_inv_cancel, map_one, Units.val_one]
  refine loc_mono ((GlobalTheory.T.etaleLocal_primitiveRoot_and_roots_of_unity q V).2.2.1 ζ _ hx) ?_
  rintro W k ⟨a, ha⟩
  refine ⟨a • resGen 1 (ζ.map k.appTop.hom), by rw [smap_nsmul, d_resGen, smul_zero], fun z => ?_⟩
  refine kum_pow ht _ _ a _ ?_
  have h₁ : ((umap (k ≫ g) (w * v⁻¹) : (Γ(W, ⊤))ˣ) : Γ(W, ⊤)) = (ζ.map k.appTop.hom).1 ^ a := by
    rw [umap_comp]; exact ha
  rw [← h₁, ← Units.val_mul, ← mul_assoc, ← map_mul, inv_mul_cancel_right]
end GlobalTheory.EtC.ClsSpec
