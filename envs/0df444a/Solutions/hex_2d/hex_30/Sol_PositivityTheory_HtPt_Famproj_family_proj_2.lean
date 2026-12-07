-- Prove2me | solution 2 for PositivityTheory.HtPt.Famproj.family_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T20:59:05.181133+00:00
-- url     : https://prove2.me/submissions/39cfef63-f68b-4449-b58b-472308baf13e

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_70.hex_9c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Hcptgen
import Definitions.hex_87.hex_cd.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLev
import Definitions.hex_ba.hex_e4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FamprojAlg
import Definitions.hex_e1.hex_29.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Famproj
import Theorems.hex_97.hex_d6.Thm_PositivityTheory_HtPt_Famproj_regAt_loc
import Theorems.hex_cc.hex_d7.Thm_PositivityTheory_HtPt_Famproj_exists_label
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_28.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_mem_of_pow_mem
import Theorems.hex_29.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_mem_eigSp
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_45.hex_5f.Thm_P2M_PositivityTheory_HtPt_Famproj_factor_om__508f9c191959
import Theorems.hex_d4.hex_38.Thm_P2M_PositivityTheory_HtPt_Famproj_om__fg_2dddc809d681
import Theorems.hex_39.hex_a2.Thm_PositivityTheory_HtPt_Famproj_exists_den
import Theorems.hex_66.hex_ce.Thm_PositivityTheory_HtPt_Famproj_exists_diff_gen
import Theorems.hex_c2.hex_58.Thm_PositivityTheory_HtPt_Famproj_factor_of_frame
import Theorems.hex_58.hex_19.Thm_PositivityTheory_HtPt_Famproj_factor_omHT
import Theorems.hex_bf.hex_a0.Thm_PositivityTheory_HtPt_Famproj_nonempty_equiv_dual
import Theorems.hex_0c.hex_0e.Thm_PositivityTheory_HtPt_Famproj_projective_of_factor
import Theorems.hex_d7.hex_c4.Thm_PositivityTheory_HtPt_Hcptgen_hcpt_generic
import Theorems.hex_fa.hex_b3.Thm_PositivityTheory_HtPt_Htat_level_param
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Famproj
open CategoryTheory AlgebraicGeometry NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
  ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
set_option maxHeartbeats 800000
namespace PositivityTheory.HtPt.Famproj
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (S : Finset ℕ) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) (p : ℕ) [Fact p.Prime] (hpS : p ∈ S) (hpq : 0 < D.p + D.q) (o : Type) [CommRing o] [Algebra o Ω] (ho : ∀ x : Ω, x ∈ (algebraMap o Ω).range ↔ ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ x = (a : Ω) / (b : Ω)) (Dc : ∀ s : {s : ∀ k, J k // mseg y s ≠ 0}, HTChart (chartRing o (mseg y) s.1) Ω (cmConj E) p (𝔐.R p) (D.p + D.q) (Module.Dual Ω 𝔐.Li)), IsHTFamily 𝔐 p o Dc → HTFree 𝔐 p → (∀ s, Module.Projective (chartRing o (mseg y) s.1) (Dc s).om' ∧ ∀ σ : E →+* Ω, Module.Projective (chartRing o (mseg y) s.1) ((Dc s).omHT σ)) ∧ (∀ σ : E →+* Ω, ∃ d : Ω, ∀ s : {s : ∀ k, J k // mseg y s ≠ 0}, ∃ ds : chartRing o (mseg y) s.1, (ds : Ω) = d ∧ GeneratesDiff σ ds) ∧ ∃ κ : Ω, IsCp p κ ∧ ∀ s : {s : ∀ k, J k // mseg y s ≠ 0}, κ ∈ chartRing o (mseg y) s.1 := by
  intro E _ _ _ H D l Xo c O _ β Y S Ω _ K _ J _ y 𝔐 p hp hpS hpq o _ _ ho Dc hF hfree
  obtain ⟨hchar, -, hprop, htate, -, -, hch⟩ := Hcptgen.hcpt_generic E H D l Xo c O β Y S Ω K J y 𝔐 p hpS o ho

  have hint : ∀ s, mseg y s ≠ 0 → ∀ z : Ω, IsIntegral ℤ z → z ∈ chartRing o (mseg y) s := fun s hs z hz => by
    obtain ⟨-, h1, h2, -⟩ := hch s hs
    obtain ⟨a, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := chartRing o (mseg y) s) hz.tower_top
    exact a.2
  have hσ : ∀ s, mseg y s ≠ 0 → ∀ (σ : E →+* Ω) (z : 𝓞 E), σ z ∈ chartRing o (mseg y) s := fun s hs σ z =>
    hint s hs _ (map_isIntegral_int σ (RingOfIntegers.isIntegral_coe z))

  have hunit : ∀ s (r : ℤ), ¬ (p : ℤ) ∣ r → ∃ u : chartRing o (mseg y) s, u * r = 1 := fun s r hr => by
    have hr0 : r ≠ 0 := fun h => hr (h ▸ dvd_zero _)
    obtain ⟨u, hu⟩ := (ho _).2 ⟨r.sign, r.natAbs, fun h => hr (Int.natCast_dvd.2 h), rfl⟩
    refine ⟨⟨_, (chartRing o (mseg y) s).algebraMap_mem u⟩, Subtype.ext ?_⟩
    have h1 : ((r.natAbs : ℕ) : Ω) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.2 hr0
    have h2 : ((r.sign : ℤ) : Ω) * r = (r.natAbs : ℕ) := by
      rw [← Int.cast_mul, Int.sign_mul_self_eq_natAbs, Int.cast_natCast]
    simp only [MulMemClass.coe_mul, hu, SubringClass.coe_intCast, OneMemClass.coe_one]
    rw [div_mul_eq_mul_div, h2, div_self h1]
  have hnm : ∀ s (m : Ideal (chartRing o (mseg y) s)), m.IsPrime → (p : chartRing o (mseg y) s) ∉ m →
      ∀ n : ℤ, n ≠ 0 → (n : chartRing o (mseg y) s) ∉ m := fun s m hm hpm n hn hnm => by
    obtain ⟨k, r, hr, rfl⟩ := WfDvdMonoid.max_power_factor' hn
      (show ¬ IsUnit (p : ℤ) from (Nat.prime_iff_prime_int.1 hp.out).not_isUnit)
    obtain ⟨u, hu⟩ := hunit s r hr
    push_cast at hnm
    rcases hm.mem_or_mem hnm with h | h
    · exact hpm (hm.mem_of_pow_mem _ h)
    · exact hm.ne_top ((Ideal.eq_top_iff_one _).2 (hu ▸ m.mul_mem_left u h))

  have hpt : ∀ s, mseg y s ≠ 0 → ∀ m : Ideal (chartRing o (mseg y) s), m.IsPrime → (p : chartRing o (mseg y) s) ∈ m →
      ∃ q : Cpt 𝔐.ξ, InChart 𝔐.ξ (mseg y) s q ∧ InFibre 𝔐.ξ p q ∧ ∀ r ∈ regAt 𝔐.ξ q, ∃ t ∉ m,
        ∃ a : chartRing o (mseg y) s, algebraMap _ Ω t * r = algebraMap _ Ω a := fun s hs m hm hpm => by
    obtain ⟨-, -, -, x, hx, hr⟩ := hch s hs
    have hl := regAt_loc (algebraMap (chartRing o (mseg y) s) Ω) Subtype.val_injective x hx ⟨m, hm⟩ (𝔐.all _)
    refine ⟨⟨x ⟨m, hm⟩, 𝔐.all _⟩, ((hr _).1 ⟨_, rfl⟩).1, ?_, hl⟩
    rintro ⟨h0, -, h1⟩
    obtain ⟨t, ht, a, ha⟩ := hl _ h1
    refine ht ?_
    have : t = a * p := Subtype.ext (by
      change (t : Ω) * _ = (a : Ω) at ha
      simp only [MulMemClass.coe_mul, SubringClass.coe_natCast, ← ha]
      field_simp)
    exact this ▸ m.mul_mem_left a hpm
  refine ⟨fun s => ?_, fun σ => ?_, ?_⟩
  · have hN := (hch s.1 s.2).1
    refine ⟨projective_of_factor fun m hm => ?_, fun σ => ?_⟩
    · have := hm.isPrime
      by_cases hpm : (p : chartRing o (mseg y) s.1) ∈ m
      · obtain ⟨q, hq, hq', hR⟩ := hpt s.1 s.2 m this hpm
        obtain ⟨U, hU, b, -, hb⟩ := hfree.1 q hq'
        obtain ⟨hb1, hb2⟩ := hb q hq' hU
        exact factor_of_frame Subtype.val_injective m _ hR _ (om'_fg _) b hb1
          ((hF.om'_loc s q hq hq').symm.trans hb2)
      · exact factor_om' _ m hpm
    · obtain ⟨s', hs'⟩ := exists_label c 𝔐.cst σ
      obtain ⟨e⟩ := nonempty_equiv_dual (𝔐.ρ.comp (H.bar : 𝓞 E →+* 𝓞 E)) (Dc s).ρΩ (hF.act s) σ (Dc s).om'
        (𝔐.Vgen s') (by
          ext x
          rw [LatBasic.mem_eigSp]
          simp only [HodgeCpt.Vgen, GlobalTheory.CompanionTheory.Ar.eigSp, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
            sub_eq_zero, LinearMap.smul_apply, LinearMap.id_apply]
          refine ⟨fun h a => (h (H.bar a)).trans (congrArg (· • x) (hs' a)), fun h a => ?_⟩
          obtain ⟨a, rfl⟩ := H.bar.surjective a
          exact (h a).trans (congrArg (· • x) (hs' a).symm))
      refine projective_of_factor fun m hm => ?_
      have := hm.isPrime
      by_cases hpm : (p : chartRing o (mseg y) s.1) ∈ m
      · obtain ⟨q, hq, hq', hR⟩ := hpt s.1 s.2 m this hpm
        obtain ⟨U, hU, b, -, hb⟩ := hfree.2 s' q hq'
        obtain ⟨hb1, hb2⟩ := hb q hq' hU
        obtain ⟨N, i1, i2, i3, f, g, t, ht, hfg⟩ := factor_of_frame Subtype.val_injective m _ hR
          ((Dc s).om'.map ((𝔐.Vgen s').dualRestrict.restrictScalars _)) ((om'_fg _).map _) b hb1 (by
            rw [← hb2, Lat.map, hF.om'_loc s q hq hq', Submodule.map_span]
            rfl)
        exact ⟨N, i1, i2, i3, f ∘ₗ e.toLinearMap, e.symm.toLinearMap ∘ₗ g, t, ht, fun x => by
          change e.symm (g (f (e x))) = _
          rw [hfg, map_smul]
          exact congrArg (t • ·) (e.symm_apply_apply x)⟩
      · obtain ⟨n, hn, hz⟩ := exists_den E
        refine factor_omHT _ m hpm σ n (hnm _ m this hpm n hn) fun k => ?_
        obtain ⟨z, hz⟩ := hz k
        exact ⟨⟨_, hσ s.1 s.2 σ z⟩, by
          change σ z = _
          rw [← hz]; simp⟩
  · obtain ⟨δ, hδ, r, hr, h⟩ := exists_diff_gen E p
    refine ⟨σ δ, fun s => ⟨⟨_, hσ s.1 s.2 σ δ⟩, rfl, le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)⟩⟩
    · rintro _ rfl
      exact ⟨δ, hδ, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hz⟩ := h x hx
      obtain ⟨u, hu⟩ := hunit s.1 r hr
      refine Submodule.mem_span_singleton.2 ⟨u * ⟨_, hσ s.1 s.2 σ z⟩, ?_⟩
      have h1 : (r : Ω) * σ x = σ z * σ δ := by simpa using congrArg (fun w : 𝓞 E => σ w) hz
      have h2 : (u : Ω) * r = 1 := by simpa using congrArg Subtype.val hu
      change (u : Ω) * σ z * σ δ = σ x
      rw [mul_assoc, ← h1, ← mul_assoc, h2, one_mul]
  · unfold IsCp
    split_ifs with h2
    · exact ⟨4, rfl, fun s => ofNat_mem _ 4⟩
    · obtain ⟨-, ζ, hζ, -⟩ := Htat.level_param E H D 𝔐.X 𝔐.t Ω 𝔐.ξ (p ^ 𝔐.R p)
        (Nat.one_le_pow _ _ hp.out.pos) hpq hprop (𝔐.tors p hpS) htate
      have hR := 𝔐.R_ge p hpS
      have h1 : IsPrimitiveRoot ((ζ : Ω) ^ p ^ (𝔐.R p - 1)) p :=
        (IsPrimitiveRoot.coe_units_iff.2 hζ).pow (pow_pos hp.out.pos _)
          (by rw [← pow_succ]; congr 1; omega)
      exact ⟨_, ⟨_, h1, rfl⟩, fun s => sub_mem (hint s.1 s.2 _ (h1.isIntegral hp.out.pos)) (one_mem _)⟩
end PositivityTheory.HtPt.Famproj
