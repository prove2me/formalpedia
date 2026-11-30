-- Prove2me | solution 1 for GlobalTheory.EtC.ClsSpec.kum_sub_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:13:54.539915+00:00
-- url     : https://prove2.me/submissions/99be2146-8594-47cd-83c2-224e68a90b2d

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
import Theorems.hex_c7.hex_a1.Thm_GlobalTheory_EtC_ClsSpec_res_sub
import Theorems.hex_3b.hex_1d.Thm_GlobalTheory_EtC_ClsSpec_loc_mono
import Theorems.hex_e3.hex_af.Thm_GlobalTheory_EtC_ClsSpec_sep
import Theorems.hex_15.hex_44.Thm_GlobalTheory_EtC_ClsSpec_kum_loc
import Theorems.hex_36.hex_52.Thm_GlobalTheory_EtC_PrimLoc_loc_mono
import Theorems.hex_49.hex_c6.Thm_GlobalTheory_EtC_loc_mono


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
theorem _root_.solution [NeZero q] (ht : IsKum q t) {U : Scheme.{0}} (hU : IsUnit (q : Γ(U, ⊤))) {v w : (Γ(U, ⊤))ˣ}
    (h : v ^ q = w ^ q) (z : (Γ(U, ⊤))ˣ) : t U v - t U (v * z) = t U w - t U (w * z) := by
  refine sep (loc_mono (kum_loc ht hU h) ?_)
  rintro V g ⟨r, -, hz⟩
  have := hz 1
  rw [mul_one, mul_one] at this
  rw [res_sub, res_sub, ht.1 V U g v hU, ht.1 V U g w hU, ht.1 V U g _ hU, ht.1 V U g _ hU]
  change t V (umap g v) - t V (umap g (v * z)) = t V (umap g w) - t V (umap g (w * z))
  rw [map_mul, map_mul, this, hz]
  abel
end GlobalTheory.EtC.ClsSpec
