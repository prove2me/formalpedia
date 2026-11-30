-- Prove2me | solution 1 for PositivityTheory.HtPt.Flagb.locFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:07:43.427036+00:00
-- url     : https://prove2.me/submissions/f9863956-4368-437e-ad34-88e54ed286bb

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_87.hex_4e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbLoc
import Definitions.hex_f7.hex_b8.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbGeo
import Definitions.hex_4e.hex_16.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ChartMonNeZero
import Theorems.hex_b9.hex_62.Thm_PositivityTheory_HtPt_Flagb_prj_mem
import Theorems.hex_09.hex_cf.Thm_PositivityTheory_HtPt_Flagb_prj_of_mem
import Theorems.hex_f1.hex_ea.Thm_PositivityTheory_HtPt_Flagb_eigProj_eq_comp
import Theorems.hex_4e.hex_93.Thm_PositivityTheory_HtPt_Flagb_span_flag
import Theorems.hex_b2.hex_d9.Thm_PositivityTheory_HtPt_Flagb_li_flag
import Theorems.hex_00.hex_49.Thm_PositivityTheory_HtPt_Flagb_exists_pt
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_d7.hex_e2.Thm_GlobalTheory_CompanionTheory_Ar_FlagGrGen_gr_isGenAt
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_exists_smul_mem
import Theorems.hex_33.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_Lat_patch_of_not
import Theorems.hex_04.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_Lat_patch_of_unique
import Theorems.hex_e2.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_mem_htDual_iff
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_55.hex_4e.Thm_PositivityTheory_HtPt_Flagb_apply_mem_of_span
import Theorems.hex_c8.hex_78.Thm_PositivityTheory_HtPt_Flagb_exists_lead
import Theorems.hex_0b.hex_e2.Thm_PositivityTheory_HtPt_Flagb_exists_smul_mem
import Theorems.hex_c4.hex_cc.Thm_PositivityTheory_HtPt_Flagb_flagStep_top
import Theorems.hex_9a.hex_7c.Thm_PositivityTheory_HtPt_Flagb_lat_stable
import Theorems.hex_fb.hex_4c.Thm_PositivityTheory_HtPt_Flagb_mem_span_of_dual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Flagb
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} {y : (Σ k, J k) → Ω} (𝔐 : HodgeCpt Y S y)
variable {𝔐}
variable {p : ℕ} {o : Type} [CommRing o] [Algebra o Ω]
namespace PositivityTheory.HtPt.Flagb
theorem _root_.solution [Fact p.Prime] (hpS : p ∈ S)
    (ho : ∀ x : Ω, x ∈ (algebraMap o Ω).range ↔ ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ x = (a : Ω) / (b : Ω))
    {Dc : ∀ s : {s : ∀ k, J k // mseg y s ≠ 0},
      HTChart (chartRing o (mseg y) s.1) Ω (cmConj E) p (𝔐.R p) (D.p + D.q) (Module.Dual Ω 𝔐.Li)}
    (hD : IsHTFamily 𝔐 p o Dc) (hfree : HTFree 𝔐 p) (Fl : 𝔐.Flag) (t : {s : ∀ k, J k // mseg y s ≠ 0})
    (s : CMType H ⊕ CMType H) (σ' : E →+* Ω) (hσ : ∀ a : 𝓞 E, σ' a = 𝔐.emb s (H.bar a)) (d : Ω) (hd : d ≠ 0)
    (g : Fin (labelRk D s) → Ω)
    (hfib : ∀ q, InChart 𝔐.ξ (mseg y) t.1 q → OverZp 𝔐 p q → ∀ e, e ∈ 𝔐.HT p s q ↔
      d • e ∈ 𝔐.M.htDual 𝔐.t.PP.L (p ^ 𝔐.R p) 𝔐.ρ (𝔐.emb s) q)
    (hoff : ∀ q, InChart 𝔐.ξ (mseg y) t.1 q → OverZp 𝔐 p q → ¬ InFibre 𝔐.ξ p q →
      unitAt 𝔐.ξ q d ∧ ∀ x : E, σ' x ∈ regAt 𝔐.ξ q)
    (hg : ∀ q, InChart 𝔐.ξ (mseg y) t.1 q → ∀ i τ, ((𝔐.V s).gr (Fl.b s) i).IsGenAt q τ →
      τ / g i ∈ regAt 𝔐.ξ q ∧ g i / τ ∈ regAt 𝔐.ξ q)
    (m : Ideal (chartRing o (mseg y) t.1)) (hm : m.IsMaximal) :
    LocFrame m (prj 𝔐 σ') (Fl.b s) ((Dc t).omHT σ') d g := by
  have hp : p.Prime := Fact.out
  obtain ⟨q, hq, hz, hR⟩ := exists_pt (𝔐 := 𝔐) hp ho t.2 m
  obtain ⟨U, hU, b, hF, hb⟩ := Fl.sub s q trivial
  have hb := hb q trivial hU
  have hbV : ∀ i, b i ∈ 𝔐.V s q := fun i => by rw [hb.2]; exact Submodule.subset_span ⟨i, rfl⟩
  have hbG : ∀ i, b i ∈ 𝔐.Vgen s := fun i => by
    rw [← span_flag Fl s, ← flagStep_top, ← hF, flagStep_top]; exact Submodule.subset_span ⟨i, rfl⟩
  have key : (∀ w ∈ (Dc t).om', ∀ i, d * w (b i) ∈ regAt 𝔐.ξ q) ∧
      ∀ w : Module.Dual Ω 𝔐.Li, w ∘ₗ prj 𝔐 σ' = w → (∀ i, d * w (b i) ∈ regAt 𝔐.ξ q) →
        ∃ w₀ ∈ Submodule.span (regAt 𝔐.ξ q) ((Dc t).om' : Set (Module.Dual Ω 𝔐.Li)), w₀ ∘ₗ prj 𝔐 σ' = w := by
    by_cases hf : InFibre 𝔐.ξ p q
    · have hV : 𝔐.V s q = 𝔐.HT p s q :=
        Lat.patch_of_unique S _ _ hpS hf fun p' hp' h => hz p' (𝔐.S_prime p' hp') h
      have hom := hD.om'_loc t q hq hf
      constructor
      · intro w hw i
        have h1 := (hfib q hq hz _).1 (hV ▸ hbV i)
        have h2 := ((𝔐.M.mem_htDual_iff _ _ _ _ q _).1 h1).2 w (by
          show w ∈ omP 𝔐 p q
          rw [hom]; exact Submodule.subset_span hw)
        simpa using h2
      · intro w hw hreg
        obtain ⟨U', hU', f, hfs, hf'⟩ := hfree.2 s q hf
        have hf' := hf' q hf hU'
        haveI : FiniteDimensional Ω (𝔐.Vgen s) := by
          rw [← span_flag Fl s]; exact FiniteDimensional.span_of_finite Ω (Set.finite_range _)
        have h1 := mem_span_of_dual (regAt 𝔐.ξ q) f hf'.1 hfs ((𝔐.Vgen s).dualRestrict w) fun e he => by
          have h2 : (e : 𝔐.Li) ∈ 𝔐.M.htDual 𝔐.t.PP.L (p ^ 𝔐.R p) 𝔐.ρ (𝔐.emb s) q := by
            refine (𝔐.M.mem_htDual_iff _ _ _ _ q _).2 ⟨e.2, fun w' hw' => ?_⟩
            have h3 : (𝔐.Vgen s).dualRestrict w' ∈ Submodule.span (regAt 𝔐.ξ q) (Set.range f) := by
              rw [← hf'.2]; exact ⟨w', hw', rfl⟩
            exact apply_mem_of_span (regAt 𝔐.ξ q) (Module.Dual.eval Ω _ e) _ (by rintro _ ⟨j, rfl⟩; exact he j) _ h3
          have h4 : d⁻¹ • (e : 𝔐.Li) ∈ 𝔐.V s q := by
            rw [hV, hfib q hq hz, smul_smul, mul_inv_cancel₀ hd, one_smul]; exact h2
          rw [hb.2] at h4
          have h5 := apply_mem_of_span (regAt 𝔐.ξ q) (d • w) _ (by rintro _ ⟨j, rfl⟩; exact hreg j) _ h4
          simpa [inv_mul_cancel_left₀ hd] using h5
        rw [← hf'.2] at h1
        obtain ⟨w₀, hw₀, h2⟩ := h1
        refine ⟨w₀, hom ▸ hw₀, ?_⟩
        rw [← hw]
        ext x
        exact LinearMap.congr_fun h2 ⟨_, prj_mem hσ x⟩
    · have hV : 𝔐.V s q = 𝔐.dR s q :=
        Lat.patch_of_not S _ _ fun p' hp' h => hf (hz p' (𝔐.S_prime p' hp') h ▸ h)
      obtain ⟨hdu, hσR⟩ := hoff q hq hz hf
      have hom := hD.om_loc t q hq hz
      have hpu : unitAt 𝔐.ξ q (p : Ω) := not_not.1 hf
      constructor
      · intro w hw i
        have h1 : (Dc t).om' ≤ (Dc t).om := sup_le (Submodule.span_le.2 (by rintro _ ⟨x, rfl⟩; exact (Dc t).h_mem x))
          (by rintro _ ⟨x, hx, rfl⟩; exact (Dc t).om.smul_mem _ hx)
        have h2 : w ∈ 𝔐.M.omLat q := by rw [hom]; exact Submodule.subset_span (h1 hw)
        exact mul_mem hdu.2.1 (h2 _ (hV ▸ hbV i : b i ∈ 𝔐.dR s q).1)
      · intro w hw hreg
        refine ⟨w, ?_, hw⟩
        have h1 : w ∈ 𝔐.M.omLat q := by
          intro e he
          have h2 : prj 𝔐 σ' e ∈ 𝔐.V s q := by
            rw [hV]
            refine ⟨?_, prj_mem hσ e⟩
            simp only [prj, eigProj, LinearMap.sum_apply, LinearMap.smul_apply]
            refine Submodule.sum_mem _ fun k _ => ?_
            haveI := 𝔐.t.act.hom (H.bar (RingOfIntegers.basis E k))
            exact Submodule.smul_mem (𝔐.M.lat q) (⟨_, hσR _⟩ : regAt 𝔐.ξ q)
              (lat_stable 𝔐.M _ _ (𝔐.act (H.bar (RingOfIntegers.basis E k))) q e he)
          rw [hb.2] at h2
          rw [← hw]
          refine apply_mem_of_span (regAt 𝔐.ξ q) w _ ?_ _ h2
          rintro _ ⟨j, rfl⟩
          have := mul_mem hdu.2.2 (hreg j)
          rwa [inv_mul_cancel_left₀ hd] at this
        rw [hom] at h1
        refine Submodule.span_le.2 ?_ h1
        intro x hx
        have h3 : ((p : chartRing o (mseg y) t.1) ^ 𝔐.R p) • x ∈ (Dc t).om' :=
          Submodule.mem_sup_right ⟨x, hx, rfl⟩
        have h4 := Submodule.smul_mem (Submodule.span (regAt 𝔐.ξ q) ((Dc t).om' : Set (Module.Dual Ω 𝔐.Li)))
          (⟨_, pow_mem hpu.2.2 (𝔐.R p)⟩ : regAt 𝔐.ξ q) (Submodule.subset_span h3)
        have h5 : ((p : Ω)⁻¹ ^ 𝔐.R p) • (((p : chartRing o (mseg y) t.1) ^ 𝔐.R p : chartRing o (mseg y) t.1) : Ω) • x
            = x := by
          rw [smul_smul]
          simp [hpu.1]
        exact h5 ▸ h4
  have hP := eigProj_eq_comp (Dc t).ρΩ (hD.act t) σ'
  refine ⟨regAt 𝔐.ξ q, hR, b, hb.1, hF, fun i => ?_, ?_, fun w hw hreg => ?_⟩
  · obtain ⟨τ, hτ⟩ := exists_lead (Fl.b s) b hF i
    have h1 := FlagGrGen.gr_isGenAt _ _ _ _ (𝔐.V s) _ (Fl.b s) b q i τ (li_flag Fl s) hF hb hτ
    exact ⟨τ, hτ, (hg q hq i τ h1).1, (hg q hq i τ h1).2, h1.1⟩
  · rintro _ ⟨w, hw, rfl⟩ i
    show d * eigProj (Dc t).ρΩ σ' w (b i) ∈ _
    rw [hP, LinearMap.comp_apply, prj_of_mem hσ (hbG i)]
    exact key.1 w hw i
  · obtain ⟨w₀, h0, rfl⟩ := key.2 w hw hreg
    refine exists_smul_mem m (regAt 𝔐.ξ q) hR _ _ ?_
    rw [← hP]
    clear hw hreg
    induction h0 using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx =>
      have : eigProj (Dc t).ρΩ σ' (c • x) = c • eigProj (Dc t).ρΩ σ' x := map_smul _ (c : Ω) x
      rw [this]; exact Submodule.smul_mem _ c hx
end PositivityTheory.HtPt.Flagb
