-- Prove2me | solution 2 for GlobalTheory.SpreadConn.geometricallyConnected_of_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:46:25.346991+00:00
-- url     : https://prove2.me/submissions/19966040-a4dd-4829-8fb3-999d01d93d18

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_c7.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitMemIdentityComponents
import Definitions.hex_1b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GeometricallyConnectedOfRatPoint
import Definitions.hex_f6.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GeometricallyConnectedBasePointFreeGenericFibre
import Definitions.hex_4c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteOfIsClosedTorusZariskiOfPowEqOne
import Definitions.hex_4f.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasicOpenGeometricallyConnectedFibresOfGen
import Theorems.hex_24.hex_60.Thm_GlobalTheory_SpreadConn_isConnected_fibre
import Theorems.hex_a4.hex_43.Thm_GlobalTheory_SpreadConn_subset_of_isPreconnected
import Theorems.hex_05.hex_af.Thm_GlobalTheory_SpreadConn_geometricallyConnected_fibre
import Theorems.hex_71.hex_f9.Thm_GlobalTheory_SpreadConn_isConnected_of_geometricallyConnected_fibre
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_02.hex_04.Thm_GlobalTheory_GenericSplit_geometricallyConnected_snd_of_range_subset
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_fe.hex_f2.Thm_GlobalTheory_exists_isOpen_inter_closure_subset_of_isConstructible
import Theorems.hex_78.hex_ef.Thm_GlobalTheory_identityComponentOpen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SpreadConn
namespace GlobalTheory.SpreadConn
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (G : Over (Sp R)) [GrpObj G], Smooth G.hom → QuasiCompact G.hom → ∀ (K : Type) [Field K] (e : R →+* K), Function.Injective e → GeometricallyConnected (pullback.snd G.hom (spMap e)) → ∃ f : R, e f ≠ 0 ∧ ∀ (F : Type) [Field F] (ψ : R →+* F), IsUnit (ψ f) → GeometricallyConnected (pullback.snd G.hom (spMap ψ)) := by
  intro R _ _ _ G _ hs hq K _ e he hgc
  obtain ⟨G₀, _, j, -, hjo, hj⟩ := GlobalTheory.identityComponentOpen (Sp R) G hs
  let U : Set G.left := Set.range j.left
  let η₀ : Sp R := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R)
  have hη : η₀ ∈ Set.range (spMap e) := ⟨(default : PrimeSpectrum K), by
    apply PrimeSpectrum.ext
    change Ideal.comap e (default : PrimeSpectrum K).asIdeal = ⊥
    have h0 : (default : PrimeSpectrum K).asIdeal = ⊥ := Ideal.eq_bot_of_prime _
    rw [h0]
    exact Ideal.comap_bot_of_injective _ he⟩
  have hgen : GeometricallyConnected (G.hom.fiberToSpecResidueField η₀) :=
    GlobalTheory.GenericSplit.geometricallyConnected_snd_of_range_subset G.hom (spMap e)
      ((Sp R).fromSpecResidueField η₀)
      (by rw [Scheme.range_fromSpecResidueField]; exact Set.singleton_subset_iff.2 hη) hgc
  have hsub0 : G.hom ⁻¹' {η₀} ⊆ U := subset_of_isPreconnected G U hj η₀
    (isConnected_of_geometricallyConnected_fibre G.hom η₀ hgen).isPreconnected
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have : CompactSpace G.left := QuasiCompact.compactSpace_of_compactSpace G.hom
  have : IsNoetherian G.left := {}
  have hUo : IsOpen U := j.left.isOpenEmbedding.isOpen_range
  have hZ : Topology.IsConstructible Uᶜ :=
    (IsRetrocompact.isConstructible hUo fun _ _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _).compl
  have hC : Topology.IsConstructible (G.hom '' Uᶜ) := G.hom.isConstructible_image hZ
  obtain ⟨V, hV, h1, h2⟩ := GlobalTheory.exists_isOpen_inter_closure_subset_of_isConstructible continuous_id hC.compl
  rw [Set.preimage_id] at h1 h2
  have hηC : η₀ ∈ (G.hom '' Uᶜ)ᶜ := by
    rintro ⟨x, hx, hxη⟩
    exact hx (hsub0 hxη)
  have hgenz : ∀ p : Sp R, η₀ ⤳ p := fun p =>
    (PrimeSpectrum.le_iff_specializes (η₀ : PrimeSpectrum R) (p : PrimeSpectrum R)).1
      (show (⊥ : Ideal R) ≤ (p : PrimeSpectrum R).asIdeal from bot_le)
  have hcl : closure (G.hom '' Uᶜ)ᶜ = Set.univ := by
    refine Set.eq_univ_of_forall fun p => ?_
    exact closure_mono (Set.singleton_subset_iff.2 hηC) (specializes_iff_mem_closure.1 (hgenz p))
  rw [hcl, Set.inter_univ] at h1 h2
  have hVne : V.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, closure_empty] at h2
    exact Set.empty_ne_univ h2
  obtain ⟨p₀, hp₀⟩ := hVne
  have hηV : η₀ ∈ V := (hgenz p₀).mem_open hV hp₀
  obtain ⟨_, ⟨f, rfl⟩, hf, hfV⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hηV hV
  refine ⟨f, fun h0 => (PrimeSpectrum.mem_basicOpen _ _).1 hf ?_, fun F _ ψ hψ => ?_⟩
  · rw [he (h0.trans (map_zero e).symm)]
    exact zero_mem _
  · let p : Sp R := spMap ψ (default : PrimeSpectrum F)
    have hpf : p ∈ (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) := by
      refine (PrimeSpectrum.mem_basicOpen f (p : PrimeSpectrum R)).2 fun hfp => ?_
      change ψ f ∈ (default : PrimeSpectrum F).asIdeal at hfp
      exact (default : PrimeSpectrum F).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hfp hψ)
    have hpC : p ∉ G.hom '' Uᶜ := h1 (hfV hpf)
    have hsub : G.hom ⁻¹' {p} ⊆ U := fun x hx => by
      by_contra hxU
      exact hpC ⟨x, hxU, hx⟩
    have hfib := geometricallyConnected_fibre G p (isConnected_fibre G U hj p hsub)
    refine GlobalTheory.GenericSplit.geometricallyConnected_snd_of_range_subset G.hom
      ((Sp R).fromSpecResidueField p) (spMap ψ) ?_ hfib
    rw [Scheme.range_fromSpecResidueField]
    rintro _ ⟨y, rfl⟩
    show spMap ψ y = p
    rw [Subsingleton.elim (α := PrimeSpectrum F) y default]
end GlobalTheory.SpreadConn
