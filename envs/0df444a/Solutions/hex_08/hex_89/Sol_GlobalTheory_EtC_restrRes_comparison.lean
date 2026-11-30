-- Prove2me | solution 1 for GlobalTheory.EtC.restrRes_comparison
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T01:30:41.329229+00:00
-- url     : https://prove2.me/submissions/2bb17087-de96-491f-98bd-997c8a4d39e8

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_69.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrPreservesHomology
import Definitions.hex_be.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsImageCocycleSemilinearSheafComplexMapStatement
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
import Definitions.hex_62.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendChainMapAlongQuasiIsoKInjectiveStatement
import Definitions.hex_53.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SheafComplexSemilinearMapCompBijectiveStatement
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AcyclicResolutionComputesEtaleCohomologyStatement
import Definitions.hex_50.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictScalarsInjectiveSheafAcyclicStatement
import Definitions.hex_75.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictScalarsResolutionComparison
import Theorems.hex_54.hex_6f.Thm_GlobalTheory_EtC_restrRes_strictlyGE
import Theorems.hex_fe.hex_a5.Thm_GlobalTheory_EtC_semiOfRestr_app
import Theorems.hex_81.hex_a3.Thm_GlobalTheory_EtC_rAug_f_zero
import Theorems.hex_6e.hex_d5.Thm_GlobalTheory_EtC_rAug_quasiIso
import Theorems.hex_fa.hex_56.Thm_GlobalTheory_T_acyclic_resolution_computes_etale_cohomology
import Theorems.hex_43.hex_e5.Thm_GlobalTheory_T_chosenInjectiveResolution_etaleSheaf_properties
import Theorems.hex_6c.hex_5e.Thm_GlobalTheory_T_extend_chainMap_along_quasiIso_kInjective
import Theorems.hex_55.hex_dd.Thm_GlobalTheory_T_restrictScalars_injective_sheaf_acyclic
import Theorems.hex_6f.hex_4a.Thm_GlobalTheory_T_sheafComplexSemilinearMap_comp_bijective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
namespace GlobalTheory.EtC
theorem _root_.solution : ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (F : Shv S),
    ∃ ρ : SemiMap (res S F) (res R ((restr φ).obj F)),
      (∀ (U : Scheme.{0}) (a : Sec F U), ρ.app U 0 (Sec.map (resι S F) a) =
        Sec.map (resι R ((restr φ).obj F)) (show Sec ((restr φ).obj F) U from a)) ∧
      ∀ (E : Spc) (n : ℤ), Function.Bijective (ρ.op.app E n) := by
  intro R S _ _ φ F
  obtain ⟨_, hinjS, hgeS, hqS, hιS, -⟩ := GlobalTheory.T.chosenInjectiveResolution_etaleSheaf_properties S F
  obtain ⟨hKR, -, hgeR, -, hιR, -⟩ := GlobalTheory.T.chosenInjectiveResolution_etaleSheaf_properties R ((restr φ).obj F)
  haveI := hgeS; haveI := hqS; haveI := hKR; haveI := hgeR
  haveI : ((rcx φ).obj (res S F)).IsStrictlyGE 0 := restrRes_strictlyGE φ (res S F)
  haveI : QuasiIso (rAug φ (resAug F)) := rAug_quasiIso φ (resAug F)
  obtain ⟨u, hu⟩ := (GlobalTheory.T.extend_chainMap_along_quasiIso_kInjective R ((restr φ).obj F) ((rcx φ).obj (res S F)) (res R ((restr φ).obj F))
    (rAug φ (resAug F))).1 (resAug _)
  refine ⟨semiOfRestr φ (res S F) u, ?_, ?_⟩
  · intro U a
    have h0 := rAug_f_zero φ (resAug F) U a
    have h1 : Sec.map ((resAug F).f 0) (Sec.map (sglι F) a) = Sec.map (resι S F) a := by
      rw [← hιS]; rfl
    have h2 : Sec.map ((rAug φ (resAug F) ≫ u).f 0) (Sec.map (sglι ((restr φ).obj F)) (show Sec ((restr φ).obj F) U from a)) =
        Sec.map (resι R ((restr φ).obj F)) (show Sec ((restr φ).obj F) U from a) := by
      rw [hu, ← hιR]; rfl
    rw [← h2, semiOfRestr_app]
    change _ = Sec.map (u.f 0) (Sec.map ((rAug φ (resAug F)).f 0) (Sec.map (sglι ((restr φ).obj F)) (show Sec ((restr φ).obj F) U from a)))
    rw [h0, h1]
    rfl
  · intro E n
    have hc := GlobalTheory.T.sheafComplexSemilinearMap_comp_bijective S R (idSemi φ (res S F)) (semiOfRestr φ (res S F) u) u
      (fun U s a => semiOfRestr_app φ (res S F) u U s a)
    have hid := (GlobalTheory.T.sheafComplexSemilinearMap_comp_bijective S R (idSemi φ (res S F)) (idSemi φ (res S F)) (𝟙 _) (fun U s a => rfl)).2
      (fun U s => Function.bijective_id) E n
    have hpush := GlobalTheory.T.acyclic_resolution_computes_etale_cohomology R ((restr φ).obj F) ((rcx φ).obj (res S F)) (rAug φ (resAug F)) u hu
      (fun t P m hm => by
        haveI := hinjS t
        exact GlobalTheory.T.restrictScalars_injective_sheaf_acyclic R S φ ((res S F).X t) P m hm) E n
    have heq : (semiOfRestr φ (res S F) u).op.app E n =
        fun x => cpush _ u n ((idSemi φ (res S F)).op.app E n x) := funext (hc.1 E n)
    rw [heq]
    exact hpush.comp hid
end GlobalTheory.EtC
