-- Prove2me | solution 1 for GlobalTheory.GenSep.valSep_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:04:35.189822+00:00
-- url     : https://prove2.me/submissions/7d9ccc26-b523-4eee-a222-af7b7220c5ec

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_1e.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_PtOfSPf
import Definitions.hex_86.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtRed
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_ae.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_AlgebraMapOLInjective
import Definitions.hex_4e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankHostDivTwo
import Definitions.hex_35.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CountQAtStGenericSectionPrimes
import Definitions.hex_97.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_AlgebraMapMemMax
import Definitions.hex_e0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenericSectionPointsInequivalentValuations
import Theorems.hex_f5.hex_8d.Thm_GlobalTheory_GenSep_exists_point
import Theorems.hex_ca.hex_fc.Thm_GlobalTheory_GenSep_cross
import Theorems.hex_14.hex_3d.Thm_GlobalTheory_GenSep_valT_apply
import Theorems.hex_74.hex_95.Thm_GlobalTheory_GenSep_val_one
import Theorems.hex_6d.hex_e4.Thm_GlobalTheory_GenSep_sep
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_af.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_T0_wa_ne_zero_of_coe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.T0
open GlobalTheory GlobalTheory.GenSep
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
variable {ζ : PtsG G la} {y : E.Pt' la} (h : FromW ζ y)
omit h
namespace GlobalTheory.GenSep
theorem _root_.solution {ι : Type} [Finite ι] (Ω : ι → Type) [∀ Z, Field (Ω Z)] [∀ Z, Algebra B.KO (Ω Z)]
    (gF : ∀ Z, (xplus X E hM).Forms →ₐ[B.KO] Ω Z) (val : ∀ Z (u : WeightFamilies.Wt D j), B.Cusp j u → Ω Z)
    (hval : ∀ Z u F, gF Z ((xplus X E hM).inc u F) = val Z u F)
    (hinj : ∀ (u : WeightFamilies.Wt D j) (F : B.Cusp j u), (∀ Z, val Z u F = 0) → F = 0)
    (hsplit : ∀ (Z : ι) (k : Fin G.N), ∃ g : B.Cusp j wL,
      gF Z ((xplus X E hM).inc wL g) = gF Z ((xplus X E hM).inc wL (G.w k)) ∧
      ∀ Z', Z' ≠ Z → gF Z' ((xplus X E hM).inc wL g) = 0)
    (hB : ∀ Z, CurveLoc.BirAt (xplus X E hM) G.N G.w (gF Z))
    (hC : ∀ Z, CurveLoc.CountQAt (xplus X E hM) la G.N G.w (gF Z))
    (htr : ∀ Z, Algebra.trdeg B.KO (Ω Z) = WeightFamilies.dimY D j)
    (y : PtsG G la → E.Pt' la) (hw : ∀ ζ, FromW ζ (y ζ)) :
    ∃ (Zc : PtsG G la → ι) (τ : ∀ ζ, Ω (Zc ζ) →+* (hw ζ).T.Fr),
      (∀ ζ, ∃ a : Ω (Zc ζ), vV (hw ζ).T.V (τ ζ a) = 1) ∧
      (∀ ζ (u : WeightFamilies.Wt D j) (F : B.Cusp j u), val (Zc ζ) u F = 0 →
          (hw ζ).ev (emb (xplus X E hM) la G.N (X.inc u F)) = 0) ∧
      (∀ ζ (u : WeightFamilies.Wt D j) (F F' : B.Cusp j u),
        τ ζ (val (Zc ζ) u F) * (hw ζ).ev (emb (xplus X E hM) la G.N (X.inc u F')) =
          τ ζ (val (Zc ζ) u F') * (hw ζ).ev (emb (xplus X E hM) la G.N (X.inc u F))) ∧
      ∀ ζ ζ', ζ ≠ ζ' → Zc ζ = Zc ζ' →
        ∃ (u : WeightFamilies.Wt D j) (F F' : B.Cusp j u),
          (hw ζ).ev (emb (xplus X E hM) la G.N (X.inc u F')) ≠ 0 ∧
          (hw ζ').ev (emb (xplus X E hM) la G.N (X.inc u F')) ≠ 0 ∧
          nval (hw ζ).T.V 1 ((hw ζ).ev (emb (xplus X E hM) la G.N (X.inc u F'))) <
            nval (hw ζ).T.V 1 ((hw ζ).ev (emb (xplus X E hM) la G.N (X.inc u F))) ∧
          nval (hw ζ').T.V 1 ((hw ζ').ev (emb (xplus X E hM) la G.N (X.inc u F'))) <
            nval (hw ζ').T.V 1 ((hw ζ').ev (emb (xplus X E hM) la G.N (X.inc u F)) -
              (hw ζ').ev (emb (xplus X E hM) la G.N (X.inc u F'))) := by
  choose Zc τ σ hσ ha hb hc using fun ζ => exists_point (xplus X E hM) la G.N G.w Ω gF
    (fun u F hF => hinj u F fun Z => (hval Z u F).symm.trans (hF Z)) hsplit hB hC (hw ζ).ev (hw ζ).s0 (hw ζ).onS
  refine ⟨Zc, τ, fun ζ => ?_, fun ζ u F hF => ha ζ u F ((hval _ u F).trans hF), fun ζ u F F' => ?_,
    fun ζ ζ' hne hZ => ?_⟩
  · obtain ⟨a, h1⟩ := val_one (hw ζ) (gF _) (htr _) (τ ζ) (σ ζ) (hσ ζ) (hb ζ) (hc ζ)
    have h0 : τ ζ a ≠ 0 := wa_ne_zero_of_coe _ (m := 1) h1
    rw [valT_apply _ h0] at h1
    exact ⟨a, by exact_mod_cast h1⟩
  · rw [← hval, ← hval]
    exact cross (xplus X E hM) la G.N G.w (gF _) (hw ζ).ev (hw ζ).s0 (τ ζ) (σ ζ) (hσ ζ) (hB _) (ha ζ) (hc ζ) u F F'
  · have hb' := hb ζ'
    have hc' := hc ζ'
    generalize τ ζ' = τ' at hb' hc'
    generalize Zc ζ' = Z' at hZ τ' hb' hc'
    subst hZ
    exact sep (hw ζ) (gF _) (htr _) (hB _) (τ ζ) (σ ζ) (hσ ζ) (hb ζ) (hc ζ) (hw ζ') τ' (σ ζ') (hσ ζ') hb' hc' hne
end GlobalTheory.GenSep
