-- Prove2me | solution 1 for GlobalTheory.EtC.ClsSpec.glue_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:55:22.999811+00:00
-- url     : https://prove2.me/submissions/5bbec17e-36e2-4068-bfff-e485ba0b6101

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
import Theorems.hex_e3.hex_52.Thm_GlobalTheory_EtC_ClsSpec_res_comp
import Theorems.hex_e6.hex_55.Thm_GlobalTheory_EtC_ClsSpec_res_id
import Theorems.hex_a6.hex_a4.Thm_GlobalTheory_EtC_ClsSpec_sx_res_comp
import Theorems.hex_c5.hex_38.Thm_GlobalTheory_EtC_ClsSpec_sx_res_id
import Theorems.hex_3b.hex_1d.Thm_GlobalTheory_EtC_ClsSpec_loc_mono
import Theorems.hex_e3.hex_af.Thm_GlobalTheory_EtC_ClsSpec_sep
import Theorems.hex_36.hex_52.Thm_GlobalTheory_EtC_PrimLoc_loc_mono
import Theorems.hex_49.hex_c6.Thm_GlobalTheory_EtC_loc_mono
import Theorems.hex_82.hex_74.Thm_GlobalTheory_T_etaleSheafSections_ext_and_glue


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
namespace GlobalTheory.EtC.ClsSpec
theorem _root_.solution (F : Shv R) {E : Spc} {p : ℕ} (Rel : ∀ U : Scheme.{0}, Sx E p U → Sec F U → Prop)
    (hex : ∀ (U : Scheme.{0}) (x : Sx E p U), Loc U fun V g => ∃ s, Rel V (x.res g) s)
    (hres : ∀ (V U : Scheme.{0}) (g : V ⟶ U) (x : Sx E p U) (s : Sec F U), Rel U x s → Rel V (x.res g) (Sec.res g s))
    (huniq : ∀ (U : Scheme.{0}) (x : Sx E p U) (s s' : Sec F U), Rel U x s → Rel U x s' → s = s') :
    ∃ a : ∀ U : Scheme.{0}, Sx E p U → Sec F U,
      (∀ (V U : Scheme.{0}) (g : V ⟶ U) (x : Sx E p U), Sec.res g (a U x) = a V (x.res g)) ∧
      ∀ (U : Scheme.{0}) (x : Sx E p U) (s : Sec F U), Rel U x s → a U x = s := by
  have key : ∀ (U : Scheme.{0}) (x : Sx E p U), ∃ a : Sec F U,
      ∀ (V : Scheme.{0}) (g : V ⟶ U) (s : Sec F V), Rel V (x.res g) s → Sec.res g a = s := by
    intro U x
    obtain ⟨S, hS, hP⟩ := hex U x
    choose s hs using hP
    obtain ⟨a, ha⟩ := (GlobalTheory.T.etaleSheafSections_ext_and_glue R F U).2 S hS s (fun V W g k hg => by
      refine huniq W (x.res (k ≫ g)) _ _ ?_ (hs _ _ _)
      rw [← sx_res_comp]
      exact hres _ _ _ _ _ (hs _ _ hg))
    refine ⟨a, fun V g s' hs' => sep ⟨S.pullback g, Scheme.etaleTopology.pullback_stable g hS, fun W k hk => ?_⟩⟩
    beta_reduce
    rw [res_comp, ha W (k ≫ g) hk]
    refine huniq W (x.res (k ≫ g)) _ _ (hs _ _ _) ?_
    rw [← sx_res_comp]
    exact hres _ _ _ _ _ hs'
  choose a ha using key
  refine ⟨a, fun V U g x => sep (loc_mono (hex V (x.res g)) ?_), fun U x s hs => ?_⟩
  · rintro W k ⟨s, hs⟩
    rw [ha V _ W k s hs, res_comp]
    exact ha U x W (k ≫ g) s (by rwa [← sx_res_comp])
  · rw [← res_id (a U x)]
    exact ha U x U (𝟙 U) s (by rwa [sx_res_id])
end GlobalTheory.EtC.ClsSpec
