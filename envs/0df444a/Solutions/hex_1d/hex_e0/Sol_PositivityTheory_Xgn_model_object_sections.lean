-- Prove2me | solution 1 for PositivityTheory.Xgn.model_object_sections
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:04:18.405843+00:00
-- url     : https://prove2.me/submissions/30b387b9-4989-4973-85be-ad9747b27bc2

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_3a.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LevClauses
import Definitions.hex_ee.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniquePoint
import Definitions.hex_9a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniformisationOfPoint
import Definitions.hex_82.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianSchemePointObject
import Definitions.hex_9b.hex_69.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_ExistsGoodLevel
import Definitions.hex_80.hex_8d.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_ModuliNonemptyOfObj
import Definitions.hex_c1.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPrincipalDim
import Definitions.hex_c9.hex_e4.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TateIsomorphismDescends
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_bf.hex_aa.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ModelObjectSections
import Theorems.hex_17.hex_36.Thm_GlobalTheory_FullPoint_exists_eq_nsmul
import Theorems.hex_66.hex_05.Thm_GlobalTheory_FullPoint_spMap_inj
import Theorems.hex_78.hex_32.Thm_GlobalTheory_TorsionFieldExt_comp_injective
import Theorems.hex_0f.hex_d6.Thm_PositivityTheory_Xgn_ModelSectionsTransport_exists_transport
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (F : IntermediateField ℚ ℂ) (hK : KA l ≤ F) (t : SAB H (Sp F)), IsPrincipal t → l.A = 1 → (∀ (k : Type) [Field k] [IsAlgClosed k] (g : F →+* k) (τ : 𝓞 E →+* k), (τ H.rt = g (IntermediateField.inclusion hK (baseKA l).ρ) → LieMult t.act (spMap g) τ D.p) ∧ (τ H.rt ≠ g (IntermediateField.inclusion hK (baseKA l).ρ) → LieMult t.act (spMap g) τ D.q)) → ∀ I : TateIso D ℂ (Over.mk (spMap (algebraMap F ℂ)) ⟶ t.G) (fun a g => g ≫ t.act.act a) (fun n g g' c => Out.WeilIs t.G t.PP.L n g g' (unitOn c)), (∀ a : D.La, ∃ s : 𝟙_ (Over (Sp F)) ⟶ t.G, toUnit _ ≫ s = I.ev l.M a) → ∃ o : Obj D l (baseKA l) (spMap (IntermediateField.inclusion hK).toRingHom), o.t = t := by
  intro E _ _ _ H D l F hK t ht hA hLie I hsec
  obtain ⟨hpr, ham, hkt⟩ := id ht
  have hM : 0 < l.M := by have := l.three_le; omega
  obtain ⟨e, he, e', he', hee⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp l.coprime)
  choose eta heta using fun a => hsec (e' • a)
  have inj := GlobalTheory.TorsionFieldExt.comp_injective (x := 𝟙 (Sp F))
    (toUnit (Over.mk (spMap (algebraMap F ℂ)))) t.G
  refine ⟨⟨t, hpr, ham, hkt, eta, fun a c => inj ?_, fun a ha => inj ?_, fun _ => 1,
    fun _ _ => (mul_one 1).symm, fun _ => rfl, ?_⟩, rfl⟩
  · show toUnit _ ≫ eta (a + c) = toUnit _ ≫ (eta a * eta c)
    rw [comp_mul, heta, heta, heta, smul_add, I.add]
  · show toUnit _ ≫ eta a = toUnit _ ≫ 1
    rw [MonObj.comp_one, heta]
    obtain ⟨c, hc⟩ := GlobalTheory.FullPoint.exists_eq_nsmul (D := D) l ((mul_comm _ _).trans l.prod) he' ha
    exact (I.ker _ hM _).mpr ⟨c, hc⟩
  intro k _ _ x β hx
  obtain ⟨g, rfl⟩ : ∃ g : F →+* k, x = spMap g :=
    ⟨(Spec.preimage x).hom, by simp [spMap, Spec.map_preimage]⟩
  have hβ : β = g.comp (IntermediateField.inclusion hK).toRingHom :=
    GlobalTheory.FullPoint.spMap_inj (by rw [spMap_comp]; exact hx.symm)
  subst hβ
  obtain ⟨J, hJ⟩ := PositivityTheory.Xgn.ModelSectionsTransport.exists_transport D t ht g (algebraMap F ℂ) I
  refine ⟨fun τ => hLie k g τ, J, ?_, fun a => ?_, fun a ha => ?_⟩
  · have a1 : J.ζ l.A = 1 := by
      have h := J.ζ_prim l.A l.A_pos
      rw [hA] at h ⊢
      exact IsPrimitiveRoot.one_right_iff.mp h
    have b1 : (baseKA l).ζ = 1 := by
      have h := (baseKA l).ζ_prim
      rw [hA] at h
      exact IsPrimitiveRoot.one_right_iff.mp h
    rw [a1, b1, map_one, Units.val_one]
  · simp only [MonObj.comp_one]
    symm
    rw [hA]
    exact (J.ker 1 one_pos a).mpr ⟨a, (one_smul ℕ a).symm⟩
  · rw [hJ l.M hM (e' • a) (eta a) (heta a)]
    obtain ⟨c, hc⟩ := GlobalTheory.FullPoint.exists_eq_nsmul (D := D) l l.prod he ha
    have h0 : J.ev l.M (e • a) = 1 := (J.ker _ hM _).mpr ⟨c, hc⟩
    calc J.ev l.M (e' • a) = J.ev l.M (e • a) * J.ev l.M (e' • a) := by rw [h0, _root_.one_mul]
      _ = J.ev l.M a := by rw [← J.add, ← add_smul, hee, one_smul]
