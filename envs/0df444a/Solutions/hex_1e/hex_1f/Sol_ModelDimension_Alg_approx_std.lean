-- Prove2me | solution 1 for ModelDimension.Alg.approx_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:15:01.55418+00:00
-- url     : https://prove2.me/submissions/6496cfa2-777b-46c7-948c-ff0be4755326

import Mathlib
import Definitions.hex_a5.hex_15.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_EventuallyRoot
import Definitions.hex_fd.hex_fc.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_IsAlgebraicStd
import Theorems.hex_de.hex_95.Thm_ModelDimension_Alg_isAlgebraic_std
import Theorems.hex_4b.hex_5b.Thm_ModelDimension_Alg_eventually_root
import Theorems.hex_f9.hex_14.Thm_ModelDimension_Alg_infinite_inter


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Filter Topology
open ModelDimension ModelDimension.Alg
namespace ModelDimension.Alg
theorem _root_.solution {F K : Type} [Field F] [NormedField K] [Algebra F K] (hH : HenselN K) {π : K} (h0 : π ≠ 0)
    (h1 : ‖π‖ < 1) (hD : Dense {x : K | IsAlgebraic F x}) {n : ℕ} {B : Type} [CommRing B] [IsDomain B] [Algebra F B]
    [Algebra (MvPolynomial (Fin n) F) B] [IsScalarTower F (MvPolynomial (Fin n) F) B]
    [Algebra.IsStandardEtale (MvPolynomial (Fin n) F) B] (ψ : B →ₐ[F] K) (S : Finset B) (ε : ℝ) (hε : 0 < ε) (g : B)
    (hg : g ≠ 0) : ∃ ψ' : B →ₐ[F] K, (∀ x, IsAlgebraic F (ψ' x)) ∧ (∀ s ∈ S, ‖ψ' s - ψ s‖ < ε) ∧ ψ' g ≠ 0 := by
  obtain ⟨P⟩ := Algebra.IsStandardEtale.nonempty_standardEtalePresentation (R := MvPolynomial (Fin n) F) (S := B)
  obtain ⟨c, hc0, hc⟩ := (isAlgebraic_std P g).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hg)
  let ev : (Fin n → K) → (MvPolynomial (Fin n) F →+* K) := fun b => (MvPolynomial.aeval b : _ →ₐ[F] K)
  have hev : ∀ r, Continuous fun b => ev b r := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C a => simpa [ev] using continuous_const
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | mul_X p i hp =>
      have : Continuous fun b : Fin n → K => ev b p * b i := hp.mul (continuous_apply i)
      simpa [ev] using this
  let a : Fin n → K := fun i => ψ (algebraMap (MvPolynomial (Fin n) F) B (MvPolynomial.X i))
  have ha : ev a = (ψ : B →+* K).comp (algebraMap (MvPolynomial (Fin n) F) B) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => by simp [ev, a])
    have : algebraMap (MvPolynomial (Fin n) F) B (MvPolynomial.C r) = algebraMap F B r :=
      (IsScalarTower.algebraMap_apply F (MvPolynomial (Fin n) F) B r).symm
    simp [ev, this]
  have hψ : ∀ p : (MvPolynomial (Fin n) F)[X], p.eval₂ (ev a) (ψ P.x) = ψ (aeval P.x p) := by
    intro p
    rw [ha, aeval_def]
    exact (hom_eval₂ p _ (ψ : B →+* K) P.x).symm
  have hc2 : ∀ p : (MvPolynomial (Fin n) F)[X],
      Continuous fun t : (Fin n → K) × K => p.eval₂ (ev t.1) t.2 := by
    intro p
    simp only [eval₂_eq_sum, Polynomial.sum]
    exact continuous_finsetSum _ fun k _ => ((hev _).comp continuous_fst).mul (continuous_snd.pow _)
  choose p m hpm using P.exists_mul_aeval_x_g_pow_eq_aeval_x
  have hg0 : P.g.eval₂ (ev a) (ψ P.x) ≠ 0 := by
    rw [hψ]; exact (P.hasMap.2.map ψ).ne_zero
  have E1 : ∀ᶠ t : (Fin n → K) × K in 𝓝 (a, ψ P.x), P.g.eval₂ (ev t.1) t.2 ≠ 0 :=
    (hc2 P.g).continuousAt.eventually_ne hg0
  have E2 : ∀ᶠ t : (Fin n → K) × K in 𝓝 (a, ψ P.x), ∀ s ∈ S,
      ‖(p s).eval₂ (ev t.1) t.2 / P.g.eval₂ (ev t.1) t.2 ^ m s - ψ s‖ < ε := by
    rw [eventually_all_finset]
    intro s _
    have hca : ContinuousAt (fun t : (Fin n → K) × K =>
        ‖(p s).eval₂ (ev t.1) t.2 / P.g.eval₂ (ev t.1) t.2 ^ m s - ψ s‖) (a, ψ P.x) := by
      have h3 : ContinuousAt (fun t : (Fin n → K) × K => P.g.eval₂ (ev t.1) t.2 ^ m s) (a, ψ P.x) :=
        ((hc2 P.g).pow (m s)).continuousAt
      have h4 := (hc2 (p s)).continuousAt.div h3 (pow_ne_zero (m s) hg0)
      exact (h4.sub continuousAt_const).norm
    refine hca.eventually (gt_mem_nhds ?_)
    show ‖(p s).eval₂ (ev a) (ψ P.x) / P.g.eval₂ (ev a) (ψ P.x) ^ m s - ψ s‖ < ε
    rw [hψ (p s), ← hpm, map_mul, map_pow, ← hψ, mul_div_cancel_right₀ _ (pow_ne_zero _ hg0), sub_self, norm_zero]
    exact hε
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (E1.and E2)
  have E3 := eventually_root hH h0 h1 ev hev P.f a (ψ P.x) (by rw [hψ, P.hasMap.1, map_zero])
    (by rw [hψ]; exact (P.hasMap.isUnit_derivative_f.map ψ).ne_zero) r hr
  obtain ⟨r', hr', hball'⟩ := Metric.eventually_nhds_iff.1 E3
  have hb : ∃ b : Fin n → K, (∀ i, b i ∈ {x : K | IsAlgebraic F x} ∩ Metric.ball (a i) (min r r')) ∧ ev b c ≠ 0 := by
    by_contra hne
    push Not at hne
    apply hc0
    apply MvPolynomial.map_injective (algebraMap F K) (algebraMap F K).injective
    refine MvPolynomial.funext_set (fun i => {x : K | IsAlgebraic F x} ∩ Metric.ball (a i) (min r r'))
      (fun i => infinite_inter h0 h1 hD _ _ (lt_min hr hr')) fun b hb => ?_
    rw [map_zero, map_zero, MvPolynomial.eval_map]
    exact hne b fun i => hb i trivial
  obtain ⟨b, hb, hbc⟩ := hb
  have hba : dist b a < min r r' := (dist_pi_lt_iff (lt_min hr hr')).2 fun i => (hb i).2
  obtain ⟨x, hx, hfx⟩ := hball' (hba.trans_le (min_le_right _ _))
  obtain ⟨e1, e2⟩ := hball (y := (b, x)) (by
    rw [Prod.dist_eq]
    exact max_lt (hba.trans_le (min_le_left _ _)) (by rwa [dist_eq_norm]))
  let L := algebraicClosure F K
  let φ : MvPolynomial (Fin n) F →ₐ[F] L := MvPolynomial.aeval fun i => ⟨b i, mem_algebraicClosure_iff.2 (hb i).1⟩
  have hφ : (algebraMap L K).comp (φ : _ →+* L) = ev b := by
    refine MvPolynomial.ringHom_ext (fun r => by simp [ev, φ]) (fun i => by simp [ev, φ])
  have hxL : x ∈ L := by
    have : IsIntegral L x := ⟨P.f.map (φ : _ →+* L), P.monic_f.map _, by rw [eval₂_map, hφ, hfx]⟩
    exact mem_algebraicClosure_iff.2 (this.isAlgebraic.restrictScalars F)
  letI : Algebra (MvPolynomial (Fin n) F) L := (φ : _ →+* L).toAlgebra
  haveI : IsScalarTower F (MvPolynomial (Fin n) F) L := IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  have hval : ∀ q : (MvPolynomial (Fin n) F)[X], algebraMap L K (aeval (⟨x, hxL⟩ : L) q) = q.eval₂ (ev b) x := by
    intro q
    rw [aeval_def, hom_eval₂, ← hφ]
    rfl
  have hm : P.HasMap (⟨x, hxL⟩ : L) := by
    refine ⟨(algebraMap L K).injective (by rw [hval, hfx, map_zero]), Ne.isUnit fun h => e1 ?_⟩
    rw [← hval, h, map_zero]
  let χ : B →ₐ[MvPolynomial (Fin n) F] L := (P.lift _ hm).comp P.equivRing.toAlgHom
  have hχ : χ P.x = ⟨x, hxL⟩ := by simp [χ]
  have hχ' : ∀ q : (MvPolynomial (Fin n) F)[X], algebraMap L K (χ (aeval P.x q)) = q.eval₂ (ev b) x := by
    intro q
    rw [← aeval_algHom_apply, hχ, hval]
  refine ⟨L.val.comp (χ.restrictScalars F), fun y => mem_algebraicClosure_iff.1 (χ y).2, fun s hs => ?_, ?_⟩
  · have h2 := e2 s hs
    have h3 := hχ' (p s)
    rw [← hpm, map_mul, map_pow, map_mul, map_pow, hχ'] at h3
    dsimp only at h2 e1
    rw [← h3, mul_div_cancel_right₀ _ (pow_ne_zero _ e1)] at h2
    exact h2
  · intro h
    obtain ⟨u, hu⟩ := hc
    apply hbc
    have h2 : ev b c = algebraMap L K (χ (algebraMap _ B c)) := by
      rw [χ.commutes, ← hφ]; rfl
    have h3 : algebraMap L K (χ g) = 0 := h
    rw [h2, hu, map_mul, map_mul, h3, zero_mul]
end ModelDimension.Alg
