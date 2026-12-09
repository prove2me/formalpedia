-- Prove2me | solution 1 for RamanujanPetersson.EtArithB2T.lpsiW_trace_frobPtL_and_weil_isos
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:10:32.595429+00:00
-- url     : https://prove2.me/submissions/e2a62139-1665-4cdd-84a6-2de2b3b5e50f

import Mathlib
import Definitions.hex_8c.hex_1e.Def_RPLib_FX_EtArithB2T_009
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtArithB2T

theorem solution
    (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)
    {Y : Scheme.{0}} (σ : Y ≅ Y) (ι : Fq →+* Γ(Y, ⊤)) :
    (∀ (K : Type) [Field K] [IsSepClosed K] (τ : K ≃+* K), (∀ x : K, τ x = x ^ Fintype.card Fq) →
      ∀ (f : Γ(Y, ⊤)) (hσ : σ.hom ≫ cls Fq Y ι f = cls Fq Y ι f) (r : ℕ)
        (s : Spec (CommRingCat.of K) ⟶ Y) (h : IsPtOver (sigK τ) σ r s) (a : Fq),
        topHom s (ι a) = ∑ i ∈ Finset.range r, ((τ : K →+* K) ^ i) (topHom s f) →
        (∀ v : ((kPt s).stalkF Λ).obj (LpsiW Fq Λ ψ σ ι f hσ).G,
          frobPtL τ σ (LpsiW Fq Λ ψ σ ι f hσ) r s h v = ψ a • v) ∧
        (Nontrivial Λ →
          LinearMap.trace Λ (((kPt s).stalkF Λ).obj (LpsiW Fq Λ ψ σ ι f hσ).G)
            (frobPtL τ σ (LpsiW Fq Λ ψ σ ι f hσ) r s h).toLinearMap = ψ a)) ∧
    (σ.hom.appTop.hom.comp ι = ι → ∀ f g : Γ(Y, ⊤), σ.hom.appTop.hom f = f → σ.hom.appTop.hom g = g →
      ∀ (hσs : σ.hom ≫ cls Fq Y ι (f + g) = cls Fq Y ι (f + g))
        (hσf : σ.hom ≫ cls Fq Y ι f = cls Fq Y ι f) (hσg : σ.hom ≫ cls Fq Y ι g = cls Fq Y ι g),
        ∃ w : WeilHom Λ (LpsiW Fq Λ ψ σ ι (f + g) hσs)
            (tensW σ (LpsiW Fq Λ ψ σ ι f hσf) (LpsiW Fq Λ ψ σ ι g hσg)),
          w.a = (sumIso Fq Λ ψ Y ι f g).hom) ∧
    (σ.hom.appTop.hom.comp ι = ι → ∀ hσ0 : σ.hom ≫ cls Fq Y ι 0 = cls Fq Y ι 0,
        ∃ w : WeilHom Λ (LpsiW Fq Λ ψ σ ι 0 hσ0) (unitW Λ σ), w.a = (zeroIso Fq Λ ψ Y ι).hom) ∧
    (σ.hom.appTop.hom.comp ι = ι → ∀ f : Γ(Y, ⊤), σ.hom.appTop.hom f = f →
      ∀ (hσn : σ.hom ≫ cls Fq Y ι (-f) = cls Fq Y ι (-f)) (hσp : σ.hom ≫ cls Fq Y ι f = cls Fq Y ι f),
        ∃ w : WeilHom Λ (tensW σ (dualLW Fq Λ ψ σ ι f hσn) (LpsiW Fq Λ ψ σ ι f hσp)) (unitW Λ σ),
          w.a = evSh (Lpsi Fq Λ ψ Y ι f) (unitSh Λ Y)) ∧
    (∀ {Y' : Scheme.{0}} (σ' : Y' ≅ Y') (p : Y' ⟶ Y) (hp : p ≫ σ.hom = σ'.hom ≫ p) (f : Γ(Y, ⊤))
        (hσ : σ.hom ≫ cls Fq Y ι f = cls Fq Y ι f)
        (hσ' : σ'.hom ≫ cls Fq Y' (p.appTop.hom.comp ι) (p.appTop.hom f) =
          cls Fq Y' (p.appTop.hom.comp ι) (p.appTop.hom f)),
        ∃ w : WeilHom Λ (pullW p hp (LpsiW Fq Λ ψ σ ι f hσ))
            (LpsiW Fq Λ ψ σ' (p.appTop.hom.comp ι) (p.appTop.hom f) hσ'),
          w.a = (pullLpsiIso Fq Λ ψ p ι f).hom) := by
  exact ⟨fun K _ _ τ hτq f hσ r s h a ha =>
      ⟨fun v => frobPt_LpsiW Fq Λ ψ τ σ hτq ι f hσ r s h a ha v,
        fun _ => trace_frobPtL_LpsiW Fq Λ ψ τ σ hτq ι f hσ r s h a ha⟩,
    fun hι f g hf hg hσs hσf hσg =>
      ⟨sumIsoW Fq Λ ψ σ ι f g hι hf hg hσs hσf hσg, sumIsoW_a Fq Λ ψ σ ι f g hι hf hg hσs hσf hσg⟩,
    fun hι hσ0 => ⟨zeroIsoW Fq Λ ψ σ ι hι hσ0, zeroIsoW_a Fq Λ ψ σ ι hι hσ0⟩,
    fun hι f hf hσn hσp =>
      ⟨dualLW_ev Fq Λ ψ σ ι f hι hf hσn hσp, dualLW_ev_a Fq Λ ψ σ ι f hι hf hσn hσp⟩,
    fun σ' p hp f hσ hσ' => ⟨pullLpsiIsoW Fq Λ ψ σ σ' p hp ι f hσ hσ', pullLpsiIsoW_a Fq Λ ψ σ σ' p hp ι f hσ hσ'⟩⟩
