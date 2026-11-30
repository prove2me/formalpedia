-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.lqa_lifts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:21:07.237133+00:00
-- url     : https://prove2.me/submissions/e68db335-743a-454f-9c7e-179775c62119

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_da.hex_3b.Thm_Formalism_MainNotions_LiftingTheory_liftb_ns
import Theorems.hex_04.hex_26.Thm_Formalism_MainNotions_LiftingTheory_liftb_aeval_mem
import Theorems.hex_49.hex_93.Thm_Formalism_MainNotions_LiftingTheory_liftb_aeval_res
import Theorems.hex_24.hex_0e.Thm_Formalism_MainNotions_LiftingTheory_liftb_mem_Z1D
import Theorems.hex_32.hex_c4.Thm_Formalism_MainNotions_LiftingTheory_liftb_map_smul
import Theorems.hex_41.hex_f3.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta___spec_7b04f26ea967
import Theorems.hex_11.hex_50.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta____cancel_60db67ff708a
import Theorems.hex_b7.hex_bf.Thm_Formalism_MainNotions_LiftingTheory_lifta_semiO
import Theorems.hex_6d.hex_14.Thm_Formalism_MainNotions_LiftingTheory_lifta_core
import Theorems.hex_bb.hex_a1.Thm_Formalism_MainNotions_LiftingTheory_lifta_ring_of
import Theorems.hex_d0.hex_d7.Thm_Formalism_MainNotions_LiftingTheory_lifta_qpow_bij
import Theorems.hex_9d.hex_40.Thm_Formalism_MainNotions_LiftingTheory_lifta_inv_of_q
import Theorems.hex_0f.hex_18.Thm_Formalism_MainNotions_LiftingTheory_lifta_Qq
import Theorems.hex_25.hex_92.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta____X_7066e1baacf0
import Theorems.hex_44.hex_e9.Thm_Formalism_MainNotions_LiftingTheory_lifta_exists_c
import Theorems.hex_e0.hex_9c.Thm_Formalism_MainNotions_LiftingTheory_lifta_JSet_eq
import Theorems.hex_65.hex_86.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta___Inv_d4b2a6db7fbc
import Theorems.hex_46.hex_45.Thm_Formalism_MainNotions_LiftingTheory_lqa_coker
import Theorems.hex_79.hex_a0.Thm_Formalism_MainNotions_LiftingTheory_lqa_ratSurj
import Theorems.hex_b4.hex_71.Thm_Formalism_MainNotions_LiftingTheory_lqa_use_lifts
import Theorems.hex_26.hex_bc.Thm_Formalism_MainNotions_LiftingTheory_lqa_defect
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5f.hex_0c.Thm_Formalism_MainNotions_LiftingTheory_liftb_unit_bij


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]
attribute [local instance] liftb_modZ liftb_towZO liftb_towZA lifta_towZ
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (W : LocWach PD LL O v n) (hp : PD.p = ℓ) (hA : CaseA W) (u : ℤ_[ℓ]ˣ)
    (hu : algebraMap ℤ_[ℓ] O (u : ℤ_[ℓ]) = ((W.χΓ W.gam : Oˣ) : O))
    (hv : PadicInt.valuation ((u : ℤ_[ℓ]) - 1) = 1) (h9 : P9π₀ W)
    {T₀ T₁ T₂ : LocLat G Qp LL O} (ι : LatHom T₀.L T₁.L) (π : LatHom T₁.L T₂.L)
    (Mi hi : ZMod n → ℕ)
    (g₀ : lifta_Good W T₀ (Mmax n Mi)) (g₁ : lifta_Good W T₁ (Mmax n Mi)) (c2 : IsCrys PD T₂.ρ)
    (hinj : Function.Injective (W.map ι)) (hπι : ∀ x, W.map π (W.map ι x) = 0)
    (hsat : ∀ x : W.DD T₀, W.map ι x ∈ W.N T₁ → x ∈ W.N T₀) (e : ℕ)
    (hses : IsSESLat (Qp := Qp) ι π) (hd : Formalism.MainNotions.DeltaInvariantLattices.p2d W ι π (Mmax n Mi))
    (d : O) (hd1 : d * (W.DelF.card : O) = 1) (hm0 : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T₀ W.π₀)
    (hCK : ∀ y ∈ W.NΔ T₂, ∃ x ∈ W.NΔ T₁, W.map π x = (PD.p ^ e : ℕ) • y)
    (c0 : IsCrys PD T₀.ρ) (hJ0 : JumpsLet W T₀ Mi hi) (hD : coreDss W) (jumps : Finset ℤ)
    (hj : jumpSet W T₀ (Mmax n Mi) (Mmax n hi) ⊆ jumps)
    (hC : lifta_Complete W T₀) (h6 : Formalism.MainNotions.DeltaInvariantLattices.wachSaturated W T₀) :
    ∀ y z : W.DD T₂, qp W ^ (Mmax n Mi) • y ∈ W.NΔ T₂ → (∃ m ∈ W.NΔ T₂, z = W.π₀ • m) →
      (y, z) ∈ W.divisibleCocycles T₂ →
      ∃ y₁ z₁ : W.DD T₁, qp W ^ (Mmax n Mi) • y₁ ∈ W.NΔ T₁ ∧ (∃ m ∈ W.NΔ T₁, z₁ = W.π₀ • m) ∧
        (y₁, z₁) ∈ W.divisibleCocycles T₁ ∧
        W.map π y₁ = (PD.p ^ (e + eUA PD.p (Mmax n Mi) (JSet jumps (Mmax n Mi))) : ℕ) • y ∧
        W.map π z₁ = (PD.p ^ (e + eUA PD.p (Mmax n Mi) (JSet jumps (Mmax n Mi))) : ℕ) • z := by
  subst hp
  have R := lifta_ring_of W h9
  obtain ⟨I, hQI, hφI, hI⟩ := hC
  have : IsAdicComplete I ↥(lifta_wach (ℓ := PD.p) W R T₀ (Mmax n Mi) g₀).N := hI
  obtain ⟨cE, hcE⟩ := R.πU.exists_right_inv
  obtain ⟨c, hc⟩ := lifta_exists_c u hv
  have hPhi : (lifta_base (ℓ := PD.p) W R).PhiX (PD.p - 1) := by
    obtain ⟨t, ht, h⟩ := R.φπ
    exact ⟨⟨t, ht⟩, Subtype.ext h⟩
  have hγX : (lifta_base (ℓ := PD.p) W R).GammaX ((u : ℤ_[PD.p]) ^ (PD.p - 1)) := by
    obtain ⟨t, ht, h⟩ := R.γπ
    refine ⟨⟨t, ht⟩, Subtype.ext ?_⟩
    change W.γA W.gam W.π₀ =
      W.π₀ * (algebraMap ℤ_[PD.p] (LetA O n) ((u : ℤ_[PD.p]) ^ (PD.p - 1)) + W.π₀ * t)
    rw [IsScalarTower.algebraMap_apply ℤ_[PD.p] O (LetA O n), map_pow, hu]
    exact h
  have hU : Units.map (algebraMap ℤ_[PD.p] O).toMonoidHom u = W.χΓ W.gam := Units.ext hu
  have hcO : ∀ x : ℤ, ((PD.p : ℕ) : O) * algebraMap ℤ_[PD.p] O (c x) =
      1 - (((W.χΓ W.gam) ^ (-x) : Oˣ) : O) := by
    intro x
    have h := congrArg (algebraMap ℤ_[PD.p] O) (hc x)
    rw [map_mul, map_natCast, map_sub, map_one] at h
    rw [h, ← hU, ← map_zpow]
    rfl
  have hstabN : ∀ x ∈ W.NΔ T₀, lifta_δ W T₀ cE x ∈ W.NΔ T₀ := by
    intro x hx
    obtain ⟨x', hx', h⟩ := g₀.γN x hx
    have : lifta_δ W T₀ cE x = x' := by
      apply lifta_π₀_cancel W T₀ cE hcE
      rw [lifta_δ_spec W T₀ cE hcE, h]
    rw [this]
    exact hx'
  have hSemi : Formalism.RepresentationBoundsCohomology.N2.SemiA (lifta_wach (ℓ := PD.p) W R T₀ (Mmax n Mi) g₀)
      ((lifta_δ W T₀ cE).restrictScalars ℤ_[PD.p]) c jumps := by
    intro y hy
    have hy' : qp W ^ (Mmax n Mi) • y ∈ W.NΔ T₀ := hy
    have hyΔ := lifta_inv_of_q W R T₀ (Mmax n Mi) y hy'.2
    change Polynomial.aeval ((lifta_δ W T₀ cE).restrictScalars ℤ_[PD.p]) _ y ∈ W.NΔ T₀
    rw [liftb_aeval_res, Polynomial.map_prod]
    have h0 := lifta_semiO W T₀ cE hcE hA hD Mi hi c0 hJ0 (fun x => algebraMap ℤ_[PD.p] O (c x)) hcO
      (Mmax n Mi) y hy'.1 hyΔ
    have hsub : ((jumpSet W T₀ (Mmax n Mi) (Mmax n hi)) ×ˢ Finset.Icc (1 : ℤ) (Mmax n Mi)).image
        (fun p : ℤ × ℤ => p.1 + p.2) ⊆ Formalism.RepresentationBoundsCohomology.N2.eigSet jumps (Mmax n Mi) :=
      Finset.image_subset_image (Finset.product_subset_product hj (Finset.Subset.refl _))
    obtain ⟨R', hR'⟩ := Finset.prod_dvd_prod_of_subset _ _
      (fun x : ℤ => (Polynomial.X - Polynomial.C (algebraMap ℤ_[PD.p] O (c x)) : Polynomial O)) hsub
    have hmap : ∏ j ∈ Formalism.RepresentationBoundsCohomology.N2.eigSet jumps (Mmax n Mi),
        (Polynomial.X - Polynomial.C (c j)).map (algebraMap ℤ_[PD.p] O) =
        ∏ j ∈ Formalism.RepresentationBoundsCohomology.N2.eigSet jumps (Mmax n Mi),
          (Polynomial.X - Polynomial.C (algebraMap ℤ_[PD.p] O (c j)) : Polynomial O) :=
      Finset.prod_congr rfl (fun j _ => by
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C])
    rw [hmap, hR', mul_comm, map_mul, Module.End.mul_apply]
    refine liftb_aeval_mem (W.NΔ T₀) _ hstabN R' _ ⟨h0, ?_⟩
    exact liftb_aeval_mem (lifta_Inv W T₀) _ (lifta_δ_Inv W R T₀ cE hcE) _ y hyΔ
  have hZ : ∀ y, (lifta_wach (ℓ := PD.p) W R T₀ (Mmax n Mi) g₀).QInv y →
      ((PD.p : ℕ) : ℤ_[PD.p]) • y ∈ (lifta_wach (ℓ := PD.p) W R T₀ (Mmax n Mi) g₀).N →
      y ∈ (lifta_wach (ℓ := PD.p) W R T₀ (Mmax n Mi) g₀).N := by
    intro y hyQ hy
    have hyQ' : qp W ^ (Mmax n Mi) • y ∈ W.NΔ T₀ := hyQ
    have hy' : ((PD.p : ℕ) : ℤ_[PD.p]) • y ∈ W.NΔ T₀ := hy
    refine ⟨h6 y ⟨1, ?_⟩, lifta_inv_of_q W R T₀ (Mmax n Mi) y hyQ'.2⟩
    rw [pow_one, Nat.cast_smul_eq_nsmul]
    have := hy'.1
    rw [Nat.cast_smul_eq_nsmul] at this
    exact this
  have hX₀ : ∀ x₀ : W.DD T₀, ∃ x, (lifta_base (ℓ := PD.p) W R).X • x = x₀ :=
    (liftb_unit_bij W T₀ W.π₀ R.πU).2
  have hinj' : Function.Injective (lifta_hom (ℓ := PD.p) W R ι (Mmax n Mi) g₀ g₁).f := hinj
  have hsat' : ∀ x₀, (lifta_hom (ℓ := PD.p) W R ι (Mmax n Mi) g₀ g₁).f x₀ ∈
      (lifta_wach (ℓ := PD.p) W R T₁ (Mmax n Mi) g₁).N →
      x₀ ∈ (lifta_wach (ℓ := PD.p) W R T₀ (Mmax n Mi) g₀).N :=
    fun x hx => ⟨hsat x hx.1, fun δ hδ => hinj (by rw [W.map_γ]; exact hx.2 δ hδ)⟩
  have hRS : Formalism.CoboundaryTransfers.RatSurj
      (lqaS (lifta_hom (ℓ := PD.p) W R ι (Mmax n Mi) g₀ g₁) hX₀ hinj' hsat') := by
    apply lqa_ratSurj
    rintro y₁ z₁ ⟨hyQ, m₁, hm₁, hz₁⟩ hw
    have hz₁' : z₁ = W.π₀ • m₁ := hz₁
    subst hz₁'
    obtain ⟨k, Y₀, x', hY₀, hx', hk⟩ := lqa_defect W R hA.2.1 ι π g₁.crys c2 (Mmax n Mi) hπι hses hd d hd1 h9 hm0
      y₁ m₁ hyQ hm₁ hw
    refine ⟨k, Y₀, W.π₀ • x', ⟨hY₀, x', hx', rfl⟩, ?_⟩
    rw [liftb_ns]
    exact hk
  have hL := lifta_core PD.p hA.2.2 ↥W.AΔ (lifta_base (ℓ := PD.p) W R) (Mmax n Mi) u jumps c rfl hPhi
    hγX hv hc (W.DD T₀) (W.DD T₁) (lqaQ (lifta_hom (ℓ := PD.p) W R ι (Mmax n Mi) g₀ g₁)) _ _ _
    (lqaS (lifta_hom (ℓ := PD.p) W R ι (Mmax n Mi) g₀ g₁) hX₀ hinj' hsat')
    ((lifta_δ W T₀ cE).restrictScalars ℤ_[PD.p]) I (lifta_δ_spec W T₀ cE hcE) (hQI _) hφI hZ hSemi 0
    (lqa_coker _ hX₀ hinj' hsat') hRS
  intro y z hy hz hyz
  obtain ⟨m, hm, hz'⟩ := hz
  obtain ⟨n₁, hn₁, hπn₁⟩ := hCK _ hy
  obtain ⟨m₁, hm₁, hπm₁⟩ := hCK m hm
  obtain ⟨y₁, hy₁⟩ := (lifta_qpow_bij W R T₁ (Mmax n Mi)).2 n₁
  have hy₁' : qp W ^ (Mmax n Mi) • y₁ = n₁ := hy₁
  have hπy₁ : W.map π y₁ = (PD.p ^ e : ℕ) • y := by
    apply (lifta_qpow_bij W R T₂ (Mmax n Mi)).1
    change qp W ^ (Mmax n Mi) • W.map π y₁ = qp W ^ (Mmax n Mi) • ((PD.p ^ e : ℕ) • y)
    rw [← liftb_map_smul, hy₁', hπn₁, smul_comm]
  have hπz₁ : W.map π (W.π₀ • m₁) = (PD.p ^ e : ℕ) • z := by
    rw [liftb_map_smul, hπm₁, hz', smul_comm]
  obtain ⟨mX, hmX, hmXe⟩ := lifta_π₀_X W R hA.2.1 T₂ m hm.1
  obtain ⟨m₁X, hm₁X, hm₁Xe⟩ := lifta_π₀_X W R hA.2.1 T₁ m₁ hm₁.1
  obtain ⟨w, hw, _⟩ := hd hses ((PD.p ^ e : ℕ) • y) ((PD.p ^ e : ℕ) • z)
    (by
      change W.Q ^ (Mmax n Mi) • ((PD.p ^ e : ℕ) • y) ∈ W.N T₂
      rw [smul_comm]
      exact (W.N T₂).smul_of_tower_mem _ ((lifta_Qq W R hA.2.1 T₂ (Mmax n Mi) y).2 hy.1))
    ⟨(PD.p ^ e : ℕ) • mX, (W.N T₂).smul_of_tower_mem _ hmX, by
      change W.X • ((PD.p ^ e : ℕ) • mX) = _
      rw [smul_comm, hmXe, hz']⟩
    ((W.divisibleCocycles T₂).smul_of_tower_mem (PD.p ^ e : ℕ) hyz)
    y₁ (W.π₀ • m₁)
    (by
      change W.Q ^ (Mmax n Mi) • y₁ ∈ W.N T₁
      exact (lifta_Qq W R hA.2.1 T₁ (Mmax n Mi) y₁).2 (by rw [hy₁']; exact hn₁.1))
    ⟨m₁X, hm₁X, hm₁Xe⟩ hπy₁ hπz₁
  obtain ⟨y₁', z₁', ⟨⟨hy₁Q, hz₁X⟩, hd₁⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩ :=
    lqa_use_lifts (lifta_hom (ℓ := PD.p) W R ι (Mmax n Mi) g₀ g₁) hX₀ hinj' hsat' _ hL y₁ (W.π₀ • m₁)
      ⟨by rw [← hy₁'] at hn₁; exact hn₁, m₁, hm₁, rfl⟩ ⟨w, hw⟩
  rw [lifta_JSet_eq, zero_add, liftb_ns] at ha hb
  have ha' : W.map ι a = y₁' - (PD.p ^ eUA PD.p (Mmax n Mi) (JSet jumps (Mmax n Mi)) : ℕ) • y₁ := ha
  have hb' : W.map ι b =
      z₁' - (PD.p ^ eUA PD.p (Mmax n Mi) (JSet jumps (Mmax n Mi)) : ℕ) • (W.π₀ • m₁) := hb
  refine ⟨y₁', z₁', hy₁Q, hz₁X, (liftb_mem_Z1D W T₁ y₁' z₁').2 hd₁, ?_, ?_⟩
  · have h0 := hπι a
    rw [ha', map_sub, map_nsmul, hπy₁, sub_eq_zero] at h0
    rw [h0, smul_smul, ← pow_add, add_comm]
  · have h0 := hπι b
    rw [hb', map_sub, map_nsmul, hπz₁, sub_eq_zero] at h0
    rw [h0, smul_smul, ← pow_add, add_comm]
end Formalism.MainNotions.LiftingTheory
