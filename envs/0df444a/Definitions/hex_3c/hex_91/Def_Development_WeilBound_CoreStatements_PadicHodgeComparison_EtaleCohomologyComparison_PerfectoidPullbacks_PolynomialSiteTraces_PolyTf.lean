-- Prove2me | Definitions.hex_3c.hex_91.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_PolyTf
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_PolyTf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T21:10:26.434485+00:00
-- url     : https://prove2.me/theorems/3c919a7b-621d-567f-b03d-62bc539bf6f6
-- title:
--   Poly Tf
-- statement:
--   Definitions and structural lemmas for Poly Tf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/PolynomialSiteTraces/PolyTf.lean

import Mathlib
import Definitions.hex_a1.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_AdmissibleMap
import Definitions.hex_81.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerEnvelopeUniversalStatement
import Definitions.hex_72.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerEnvelopeExpansionStatement
import Definitions.hex_4c.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedEnvelopeFiltrationQuotientStatement
import Definitions.hex_0d.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedEnvelopeTorsionFreeStatement
import Theorems.hex_aa.hex_51.Thm_CrystallineSemistableComparison_Pb_Site_inU_hom
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_ea.hex_26.Thm_GlobalTheory_LogCris_Thick_pdPow_anti
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_cb.hex_0b.Thm_GlobalTheory_T_divided_power_envelope_expansion
import Theorems.hex_9d.hex_e8.Thm_GlobalTheory_T_divided_power_envelope_universal
import Theorems.hex_39.hex_17.Thm_GlobalTheory_T_truncated_envelope_torsion_free
import Theorems.hex_d5.hex_b4.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Fil_map_fil_le_414bebbff883
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers GlobalTheory.PDA
namespace CrystallineSemistableComparison.Pb.Site
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {X : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}
theorem trAdm (T : Thick (nlFun γ 0 X q κ)) (l s : ℕ) (hT : TF l s T) :
    (0 ≠ 0 → IsNilpotent ((0 : ℕ) : trB T s)) ∧ (0 = 0 → IsNilpotent (trJ T s)) :=
  ⟨fun h => absurd rfl h, fun _ => (GlobalTheory.T.truncated_envelope_torsion_free T.δ l s (trD T s) (trD_spec T s).1 hT.1 hT.2).2.2⟩
def trH (T : Thick (nlFun γ 0 X q κ)) (s : ℕ)
    (adm : (0 ≠ 0 → IsNilpotent ((0 : ℕ) : trB T s)) ∧ (0 = 0 → IsNilpotent (trJ T s))) : T ⟶ polyTr T s adm :=
  homOf T (trF T s) (trJ T s) (trD T s) (trF_le T s) (trF_dp T s) adm
def trDesc (T : Thick (nlFun γ 0 X q κ)) (s : ℕ)
    (adm : (0 ≠ 0 → IsNilpotent ((0 : ℕ) : trB T s)) ∧ (0 = 0 → IsNilpotent (trJ T s))) {T' : Thick (nlFun γ 0 X q κ)} (φ : T ⟶ T')
    (G : trB T s →+* T'.B) (hG : G.comp (trF T s) = φ.φ) (hGd : IsDPMorphism (trD T s) T'.δ G)
    (hle : trJ T s ≤ T'.J.comap G) : polyTr T s adm ⟶ T' :=
  descOf φ G hG hGd hle
theorem trSum (T : Thick (nlFun γ 0 X q κ)) (s : ℕ) (b : ℕ →₀ T.B) :
    (b.sum fun k c => trF T s c * (trD T s).dpow k (Ideal.Quotient.mk (trI T s) ((pq T.B).e 1))) =
      Ideal.Quotient.mk (trI T s) (b.sum fun k c => algebraMap T.B (pq T.B).P c * (eta T.δ).dpow k ((pq T.B).e 1)) := by
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun k _ => ?_
  rw [map_mul, (trD_spec T s).1.2 _ (Ideal.mem_sup_right (Ideal.subset_span ⟨0, rfl⟩))]
  rfl
theorem polyTr_mem (l s : ℕ) (𝒱 : Set X.Opens)
    (T : (St (γ := γ) (p := 0) (q := q) (κ := κ) (TF l s) 𝒱).FullSubcategory) :
    St (TF l s) 𝒱 (polyTr T.obj s (trAdm T.obj l s T.property.1)) := by
  have h := GlobalTheory.T.truncated_envelope_torsion_free T.obj.δ l s (trD T.obj s) (trD_spec T.obj s).1 T.property.1.1 T.property.1.2
  refine ⟨⟨h.1, h.2.1⟩, ?_⟩
  obtain ⟨V, hV, hT⟩ := T.property.2
  exact ⟨V, hV, inU_hom (trH T.obj s _) hT⟩
def polyTf (l s : ℕ) (𝒱 : Set X.Opens) : Poly (sP (St (γ := γ) (p := 0) (q := q) (κ := κ) (TF l s) 𝒱)) where
  P T := ⟨polyTr T.obj s (trAdm T.obj l s T.property.1), polyTr_mem l s 𝒱 T⟩
  j T := ObjectProperty.homMk (trH T.obj s _)
  X T := Ideal.Quotient.mk (trI T.obj s) ((pq T.obj.B).e 1)
  X_mem T := Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (Ideal.subset_span ⟨0, rfl⟩))
  univ {T T'} φ x hx := by
    obtain ⟨F, ⟨hF, hF1, hFd⟩, hFu⟩ := GlobalTheory.T.divided_power_envelope_universal T.obj.δ T'.obj.δ φ.hom.φ φ.hom.dp x hx
    have hK : ∀ a ∈ trI T.obj s, F a = 0 := by
      intro a ha
      have h1 : F a ∈ fil T'.obj.δ (max s 1) := FubiniStudyChowHeightFormula₂.Adr.Fil.map_fil_le _ _ F hFd _ (Ideal.mem_map_of_mem F ha)
      have h2 : T'.obj.pdPow (max s 1) ≤ T'.obj.pdPow s := T'.obj.pdPow_anti (le_max_left _ _)
      have h3 := h2 h1
      rw [T'.property.1.1, Ideal.mem_bot] at h3
      exact h3
    let G : trB T.obj s →+* T'.obj.B := Ideal.Quotient.lift _ F hK
    have hGF : G.comp (Ideal.Quotient.mk (trI T.obj s)) = F := Ideal.Quotient.lift_comp_mk _ _ _
    have hGd : IsDPMorphism (trD T.obj s) T'.obj.δ G := (trD_spec T.obj s).2 _ _ _ G (by rw [hGF]; exact hFd)
    have hG : G.comp (trF T.obj s) = φ.hom.φ := by
      rw [← hF, ← hGF]
      rfl
    have hle : trJ T.obj s ≤ T'.obj.J.comap G := Ideal.map_le_iff_le_comap.1 hGd.1
    refine ⟨ObjectProperty.homMk (trDesc T.obj s _ φ.hom G hG hGd hle), ?_, ?_⟩
    · refine And.intro ?_ ?_
      · ext1
        exact CrystallineSemistableComparison.Pb.hom_ext hG
      · exact hF1
    · rintro ψ ⟨h1, h2⟩
      ext1
      refine CrystallineSemistableComparison.Pb.hom_ext ?_
      change ψ.hom.φ = G
      refine Ideal.Quotient.ringHom_ext ?_
      rw [hGF]
      refine hFu _ ⟨?_, h2, ?_⟩
      · exact congrArg (fun f => f.hom.φ) h1
      · exact IsDPMorphism.comp _ ψ.hom.dp (trD_spec T.obj s).1
  span T z := by
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨b, rfl⟩ := GlobalTheory.T.divided_power_envelope_expansion T.obj.δ w
    exact ⟨b, (trSum T.obj s b).symm⟩
end CrystallineSemistableComparison.Pb.Site


