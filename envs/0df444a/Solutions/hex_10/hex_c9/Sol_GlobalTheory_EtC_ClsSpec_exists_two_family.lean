-- Prove2me | solution 1 for GlobalTheory.EtC.ClsSpec.exists_two_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:17:51.360908+00:00
-- url     : https://prove2.me/submissions/1a1a9e66-5965-44f7-a5f5-2a4957a2227d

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
import Theorems.hex_48.hex_65.Thm_GlobalTheory_EtC_ClsSpec_res_add
import Theorems.hex_c7.hex_a1.Thm_GlobalTheory_EtC_ClsSpec_res_sub
import Theorems.hex_3b.hex_1d.Thm_GlobalTheory_EtC_ClsSpec_loc_mono
import Theorems.hex_21.hex_44.Thm_GlobalTheory_EtC_ClsSpec_loc_and
import Theorems.hex_06.hex_56.Thm_GlobalTheory_EtC_ClsSpec_glue_family
import Theorems.hex_f6.hex_6c.Thm_GlobalTheory_EtC_ClsSpec_kum_two_eq
import Theorems.hex_35.hex_3f.Thm_GlobalTheory_EtC_ClsSpec_root_loc
import Theorems.hex_36.hex_52.Thm_GlobalTheory_EtC_PrimLoc_loc_mono
import Theorems.hex_4d.hex_a7.Thm_GlobalTheory_EtC_loc_and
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
theorem _root_.solution [NeZero q] (ht : IsKum q t) {E : Spc} {p : ℕ}
    (hq : ∀ (U : Scheme.{0}) (_ : Sx E p U), IsUnit (q : Γ(U, ⊤))) (u u' : ∀ U : Scheme.{0}, Sx E p U → (Γ(U, ⊤))ˣ)
    (hu : ∀ (V U : Scheme.{0}) (g : V ⟶ U) (x : Sx E p U), u V (x.res g) = umap g (u U x))
    (hu' : ∀ (V U : Scheme.{0}) (g : V ⟶ U) (x : Sx E p U), u' V (x.res g) = umap g (u' U x)) :
    ∃ a : ∀ U : Scheme.{0}, Sx E p U → Sec ((res _ (tw q 1)).X 0) U,
      (∀ (V U : Scheme.{0}) (g : V ⟶ U) (x : Sx E p U), Sec.res g (a U x) = a V (x.res g)) ∧
      ∀ (U : Scheme.{0}) (x : Sx E p U) (v w : (Γ(U, ⊤))ˣ), v ^ q = u U x → w ^ q = u' U x →
        a U x = t U v + t U w - t U (v * w) := by
  obtain ⟨a, ha, hs⟩ := glue_family ((res _ (tw q 1)).X 0) (E := E) (p := p)
    (fun U x s => ∃ v w, v ^ q = u U x ∧ w ^ q = u' U x ∧ s = t U v + t U w - t U (v * w))
    (fun U x => loc_mono (loc_and (root_loc (hq U x) (u U x)) (root_loc (hq U x) (u' U x))) fun V g ⟨⟨v, hv⟩, w, hw⟩ =>
      ⟨_, v, w, hv.trans (hu V U g x).symm, hw.trans (hu' V U g x).symm, rfl⟩)
    (by
      rintro V U g x s ⟨v, w, hv, hw, rfl⟩
      refine ⟨umap g v, umap g w, by rw [← map_pow, hv, hu], by rw [← map_pow, hw, hu'], ?_⟩
      rw [res_sub, res_add, ht.1 V U g v (hq U x), ht.1 V U g w (hq U x), ht.1 V U g _ (hq U x), ← map_mul])
    (by
      rintro U x s s' ⟨v, w, hv, hw, rfl⟩ ⟨v', w', hv', hw', rfl⟩
      exact kum_two_eq ht (hq U x) (hv.trans hv'.symm) (hw.trans hw'.symm))
  exact ⟨a, ha, fun U x v w hv hw => hs U x _ ⟨v, w, hv, hw, rfl⟩⟩
end GlobalTheory.EtC.ClsSpec
