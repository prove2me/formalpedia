-- Prove2me | Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
-- name    : Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T10:18:47.533748+00:00
-- url     : https://prove2.me/theorems/e874efe5-59a3-4b57-9b06-2d9b2beccd03
-- title:
--   Linear Independent Eig Proj
-- statement:
--   Definitions and structural lemmas for Linear Independent Eig Proj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Theorems.hex_29.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_mem_eigSp
import Theorems.hex_15.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_Lat_IsVBOn_dual
import Theorems.hex_05.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_unitAt_prod
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
section Defs
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
def detLat {F : Type} [AddCommGroup F] [Module Ω F] (L : Lat ξ F) {r : ℕ} (u : Fin r → F) : Lat ξ Ω := fun p =>
  Submodule.span (regAt ξ p)
    {t | ∃ A : Matrix (Fin r) (Fin r) Ω, L.IsFrameAt (fun i => ∑ j, A i j • u j) p ∧ t = A.det}
variable {E : Type} [Field E] [NumberField E] {V : Type} [AddCommGroup V] [Module Ω V]
structure HodgeLat (L : Lat ξ V) (ρ : 𝓞 E →+* Module.End Ω V) (bar : 𝓞 E ≃+* 𝓞 E) (r : ℕ) where

  ρH : 𝓞 E →+* Module.End Ω (V × Module.Dual Ω V)

  HL : Lat ξ (V × Module.Dual Ω V)
  act_fst : ∀ a y, (ρH a y).1 = ρ a y.1
  act_inr : ∀ a φ, ρH a (0, φ) = (0, φ ∘ₗ ρ (bar a))
  map_fst : HL.map (LinearMap.fst Ω V (Module.Dual Ω V)) = L
  comap_inr : HL.comap (LinearMap.inr Ω V (Module.Dual Ω V)) = L.dual
  free : ∀ p : Cpt ξ, ∃ U : X.Opens, p.1 ∈ U ∧ ∃ x : Fin r → V × Module.Dual Ω V,
    ∀ q : Cpt ξ, q.1 ∈ U → HT.IsFreeOn ρH (HL q) x
  vb : L.IsVB (Module.finrank Ω V) ⊤
variable {L : Lat ξ V} {ρ : 𝓞 E →+* Module.End Ω V} {bar : 𝓞 E ≃+* 𝓞 E} {r : ℕ}
def HodgeLat.quot (𝓗 : HodgeLat L ρ bar r) (σ : E →+* Ω) : Lat ξ (V × Module.Dual Ω V) :=
  𝓗.HL.map (HT.eigProj 𝓗.ρH σ)
def HodgeLat.DegZero (𝓗 : HodgeLat L ρ bar r) (σ : E →+* Ω) (ϖ : Ω) : Prop :=
  ∀ u : Fin r → V × Module.Dual Ω V, LinearIndependent Ω u →
    Submodule.span Ω (Set.range u) = HT.eigSp 𝓗.ρH σ → NumTrivMod (detLat (𝓗.quot σ) u) ϖ
def IsAdapted {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (ρH : 𝓞 E →+* Module.End K (W × Module.Dual K W)) (σ : E →+* K) {p q : ℕ} (v : Fin p → W) (w : Fin q → W)
    (u : Fin (p + q) → W × Module.Dual K W) : Prop :=
  (∀ i, u i ∈ HT.eigSp ρH σ) ∧ (∀ i, (u (Fin.castAdd q i)).1 = v i) ∧
    ∀ j, (u (Fin.natAdd p j)).1 = 0 ∧ ∀ j', (u (Fin.natAdd p j)).2 (w j') = if j = j' then 1 else 0
end Defs
namespace HodgeDeterminantLattice
section Det
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {F : Type} [AddCommGroup F] [Module Ω F] {r : ℕ}
theorem mem_span_iff {A : Subring Ω} {t : Ω} (ht : t ≠ 0) {y : Ω} :
    y ∈ Submodule.span A {t} ↔ y / t ∈ A := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    rw [show c • t = (c : Ω) * t from rfl, mul_div_cancel_right₀ _ ht]
    exact c.2
  · intro h
    exact ⟨⟨_, h⟩, div_mul_cancel₀ _ ht⟩
theorem sum_smul_sum (C A : Matrix (Fin r) (Fin r) Ω) (u : Fin r → F) (i : Fin r) :
    ∑ j, C i j • ∑ k, A j k • u k = ∑ k, (C * A) i k • u k := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm
theorem det_ne_zero {A : Matrix (Fin r) (Fin r) Ω} {u : Fin r → F}
    (h : LinearIndependent Ω fun i => ∑ j, A i j • u j) : A.det ≠ 0 := by
  intro h0
  obtain ⟨c, hc, e⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hc (funext (Fintype.linearIndependent_iff.1 h c ?_))
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← Finset.sum_smul]
  have := congrFun e k
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
  rw [this, zero_smul]
theorem detLat_of_frame {L : Lat ξ F} {u : Fin r → F} (hu : LinearIndependent Ω u) {p : Cpt ξ}
    {A : Matrix (Fin r) (Fin r) Ω} (hA : L.IsFrameAt (fun i => ∑ j, A i j • u j) p) :
    (detLat L u).IsGenAt p A.det := by
  refine ⟨det_ne_zero hA.1, le_antisymm ?_ ?_⟩
  · rw [detLat, Submodule.span_le]
    rintro _ ⟨B, hB, rfl⟩
    have h1 : ∀ i, ∃ c : Fin r → regAt ξ p, ∑ j, c j • ∑ k, A j k • u k = ∑ j, B i j • u j := fun i => by
      rw [← Submodule.mem_span_range_iff_exists_fun, ← hA.2, hB.2]
      exact Submodule.subset_span ⟨i, rfl⟩
    choose C hC using h1
    have e : B = (regAt ξ p).subtype.mapMatrix (Matrix.of C) * A := by
      ext i k
      have h2 := (hC i).symm.trans (sum_smul_sum ((regAt ξ p).subtype.mapMatrix (Matrix.of C)) A u i)
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h2
      simp only [← sub_smul] at h2
      exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hu _ h2 k)
    rw [e, Matrix.det_mul, ← RingHom.map_det]
    exact Submodule.mem_span_singleton.2 ⟨_, rfl⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨A, hA, rfl⟩
example (p : Cpt ξ) {a b c d : Ω} (h : LinearIndependent Ω ![(a, b), (c, d)]) :
    (detLat (fun q => Submodule.span (regAt ξ q) (Set.range ![(a, b), (c, d)]) : Lat ξ (Ω × Ω))
      ![(1, 0), (0, 1)]).IsGenAt p (a * d - b * c) := by
  have e : (fun i => ∑ j, !![a, b; c, d] i j • ![((1 : Ω), (0 : Ω)), (0, 1)] j) = ![(a, b), (c, d)] := by
    funext i
    fin_cases i <;> simp
  rw [← Matrix.det_fin_two_of]
  exact detLat_of_frame (by rw [LinearIndependent.pair_iff]; simp) (by rw [e]; exact ⟨h, rfl⟩)
end Det
section Eig
variable {A : Type} [CommRing A] {K : Type} [Field K] [Algebra A K]
  {V : Type} [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower A K V]
  {E : Type} [Field E] [NumberField E] {ρ : 𝓞 E →+* Module.End K V} (σ : E →+* K)
variable {X : Submodule A V} {N : ℕ} {t : Fin N → V}
end Eig
end HodgeDeterminantLattice
namespace HodgeLat
open HodgeDeterminantLattice
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [Field E] [NumberField E] {V : Type} [AddCommGroup V] [Module Ω V]
  {L : Lat ξ V} {ρ : 𝓞 E →+* Module.End Ω V} {bar : 𝓞 E ≃+* 𝓞 E} {r : ℕ} (𝓗 : HodgeLat L ρ bar r) (σ : E →+* Ω)
end HodgeLat
namespace HodgeInh
open HodgeDeterminantLattice
section General
variable {Ω : Type} [Field Ω] {E : Type} [Field E] [NumberField E]
def scal (W : Type) [AddCommGroup W] [Module Ω W] (χ : 𝓞 E →+* Ω) : 𝓞 E →+* Module.End Ω W :=
  (algebraMap Ω (Module.End Ω W)).comp χ
def chi (σ : E →+* Ω) : 𝓞 E →+* Ω := σ.comp (algebraMap (𝓞 E) E)
def actH (σ : E →+* Ω) (bar : 𝓞 E ≃+* 𝓞 E) : 𝓞 E →+* Module.End Ω (Ω × Module.Dual Ω Ω) :=
  (LinearMap.prodMapRingHom Ω Ω (Module.Dual Ω Ω)).comp
    (RingHom.prod (scal Ω (chi σ)) (scal (Module.Dual Ω Ω) ((chi σ).comp bar.toRingHom)))
omit [NumberField E] in

theorem actH_apply (σ : E →+* Ω) (bar : 𝓞 E ≃+* 𝓞 E) (a : 𝓞 E) (y : Ω × Module.Dual Ω Ω) :
    actH σ bar a y = (chi σ a * y.1, chi σ (bar a) • y.2) := rfl
def latH (A : Subring Ω) (δ t : Ω) : Submodule A (Ω × Module.Dual Ω Ω) where
  carrier := {y | y.1 / t ∈ A ∧ y.1 / t / δ - t * y.2 1 ∈ A}
  zero_mem' := by simp [A.zero_mem]
  add_mem' := fun {a b} ha hb => ⟨by simpa [add_div] using A.add_mem ha.1 hb.1, by
    convert A.add_mem ha.2 hb.2 using 1
    simp; ring⟩
  smul_mem' := fun c y hy => ⟨by
    convert A.mul_mem c.2 hy.1 using 1
    change (c : Ω) * y.1 / t = _
    ring, by
    convert A.mul_mem c.2 hy.2 using 1
    change (c : Ω) * y.1 / t / δ - t * ((c : Ω) * y.2 1) = _
    ring⟩
theorem mem_latH {A : Subring Ω} {δ t : Ω} {y : Ω × Module.Dual Ω Ω} :
    y ∈ latH A δ t ↔ y.1 / t ∈ A ∧ y.1 / t / δ - t * y.2 1 ∈ A := Iff.rfl
theorem dual_ext {φ ψ : Module.Dual Ω Ω} (h : φ 1 = ψ 1) : φ = ψ := LinearMap.ext_ring h
theorem dual_apply (φ : Module.Dual Ω Ω) (e : Ω) : φ e = e * φ 1 := by
  rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
def gen (δ t : Ω) : Ω × Module.Dual Ω Ω := (t, (δ * t)⁻¹ • LinearMap.id)
variable (σ : E →+* Ω) (bar : 𝓞 E ≃+* 𝓞 E) (ω : 𝓞 E)
theorem isFreeOn_latH (A : Subring Ω) (hA : ∀ a, chi σ a ∈ A) (h2 : Module.finrank ℚ E = 2)
    (hω : ω - bar ω ≠ 0) (hdvd : ∀ a, ω - bar ω ∣ a - bar a) {t : Ω} (ht : t ≠ 0) :
    HT.IsFreeOn (actH σ bar) (latH A (chi σ (ω - bar ω)) t) (fun _ : Fin 1 => gen (chi σ (ω - bar ω)) t) := by
  classical
  set δ := chi σ (ω - bar ω) with hδ
  have hδ0 : δ ≠ 0 := by
    rw [hδ, chi, RingHom.comp_apply, map_ne_zero, Ne, FaithfulSMul.algebraMap_eq_zero_iff]
    exact hω
  have hspan : latH A δ t = Submodule.span A (Set.range
      fun q : Fin 1 × Module.Free.ChooseBasisIndex ℤ (𝓞 E) =>
        actH σ bar (RingOfIntegers.basis E q.2) (gen δ t)) := by
    apply le_antisymm
    · have key : ∀ a, actH σ bar a (gen δ t) ∈ Submodule.span A (Set.range
          fun q : Fin 1 × Module.Free.ChooseBasisIndex ℤ (𝓞 E) =>
            actH σ bar (RingOfIntegers.basis E q.2) (gen δ t)) := by
        intro a
        rw [← (RingOfIntegers.basis E).sum_repr a, map_sum, LinearMap.sum_apply]
        refine Submodule.sum_mem _ fun k _ => ?_
        rw [map_zsmul, LinearMap.smul_apply]
        exact zsmul_mem (Submodule.subset_span (Set.mem_range.2 ⟨(0, k), rfl⟩)) _
      rintro y ⟨h1, h2⟩
      have e : y = (⟨y.1 / t - (y.1 / t / δ - t * y.2 1) * chi σ ω, A.sub_mem h1 (A.mul_mem h2 (hA ω))⟩ : A) •
          actH σ bar 1 (gen δ t) + (⟨_, h2⟩ : A) • actH σ bar ω (gen δ t) := by
        have hb : chi σ (bar ω) = chi σ ω - δ := by rw [hδ, map_sub]; ring
        refine Prod.ext ?_ (dual_ext ?_)
        · simp [actH_apply, gen, Subring.smul_def]; field_simp; ring
        · simp [actH_apply, gen, Subring.smul_def, hb]; field_simp; ring
      rw [e]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (key _)) (Submodule.smul_mem _ _ (key _))
    · rw [Submodule.span_le]
      rintro _ ⟨q, rfl⟩
      obtain ⟨n, hn⟩ := hdvd (RingOfIntegers.basis E q.2)
      have hn' := congrArg (chi σ) hn
      rw [map_sub, map_mul, ← hδ] at hn'
      refine ⟨?_, ?_⟩
      · simpa [actH_apply, gen, ht] using hA _
      · convert hA n using 1
        simp [actH_apply, gen]
        field_simp
        linear_combination hn'
  have htop : Submodule.span Ω (latH A δ t : Set (Ω × Module.Dual Ω Ω)) = ⊤ := by
    rw [eq_top_iff]
    rintro y -
    have h1 : gen δ t ∈ latH A δ t := ⟨by simp [gen, ht, A.one_mem], by
      convert A.zero_mem using 1
      simp [gen]; field_simp; ring⟩
    have h2 : ((0, t⁻¹ • LinearMap.id) : Ω × Module.Dual Ω Ω) ∈ latH A δ t := ⟨by simp [A.zero_mem], by
      simp [ht, A.one_mem]⟩
    have e : y = (y.1 / t) • gen δ t + (t * y.2 1 - y.1 / t / δ) • ((0, t⁻¹ • LinearMap.id) : Ω × Module.Dual Ω Ω) := by
      refine Prod.ext ?_ (dual_ext ?_)
      · simp [gen, ht]
      · simp [gen]; field_simp; ring
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span h1))
      (Submodule.smul_mem _ _ (Submodule.subset_span h2))
  refine ⟨?_, htop, hspan⟩
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · rw [hspan, Submodule.span_span_of_tower] at htop
    exact htop.ge
  · rw [Fintype.card_prod, ← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, h2]
    simp
variable {X : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ X}
def hodge (hA : ∀ p a, chi σ a ∈ regAt ξ p) (h2 : Module.finrank ℚ E = 2)
    (hω : ω - bar ω ≠ 0) (hdvd : ∀ a, ω - bar ω ∣ a - bar a) (L : Lat ξ Ω) (HL : Lat ξ (Ω × Module.Dual Ω Ω))
    (hloc : ∀ p : Cpt ξ, ∃ U : X.Opens, p.1 ∈ U ∧ ∃ t : Ω, t ≠ 0 ∧ ∀ q : Cpt ξ, q.1 ∈ U →
      L q = Submodule.span (regAt ξ q) {t} ∧ HL q = latH (regAt ξ q) (chi σ (ω - bar ω)) t) :
    HodgeLat L (scal Ω (chi σ)) bar 1 where
  ρH := actH σ bar
  HL := HL
  act_fst := fun _ _ => rfl
  act_inr := fun a φ => Prod.ext (by simp [actH_apply]) (dual_ext (by
    change chi σ (bar a) * φ 1 = φ (chi σ (bar a) * 1)
    rw [dual_apply φ (_ * 1), mul_one]))
  map_fst := by
    funext p
    obtain ⟨U, hU, t, ht, h⟩ := hloc p
    obtain ⟨h1, h3⟩ := h p hU
    ext y
    simp only [Lat.map, h1, h3, mem_span_iff ht]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz.1
    · intro hy
      refine ⟨(y, (y / t / chi σ (ω - bar ω) / t) • LinearMap.id), ⟨hy, ?_⟩, rfl⟩
      convert (regAt ξ p).zero_mem using 1
      simp; field_simp; ring
  comap_inr := by
    funext p
    obtain ⟨U, hU, t, ht, h⟩ := hloc p
    obtain ⟨h1, h3⟩ := h p hU
    ext φ
    change ((0, φ) : Ω × Module.Dual Ω Ω) ∈ HL p ↔ ∀ e ∈ L p, φ e ∈ regAt ξ p
    rw [h1, h3, mem_latH]
    simp only [zero_div, zero_mem, true_and, zero_sub, neg_mem_iff, mem_span_iff ht]
    constructor
    · intro hφ e he
      convert mul_mem he hφ using 1
      rw [dual_apply φ e]; field_simp
    · intro hφ
      rw [← dual_apply]
      exact hφ t (by simp [ht, one_mem])
  free := fun p => by
    obtain ⟨U, hU, t, ht, h⟩ := hloc p
    exact ⟨U, hU, _, fun q hq => (h q hq).2 ▸ isFreeOn_latH σ bar ω _ (hA q) h2 hω hdvd ht⟩
  vb := fun p _ => by
    obtain ⟨U, hU, t, ht, h⟩ := hloc p
    rw [Module.finrank_self]
    refine ⟨U, hU, fun _ => t, ?_, fun q _ hq => ⟨?_, ?_⟩⟩
    · rw [Set.range_const, eq_top_iff]
      exact fun y _ => Submodule.mem_span_singleton.2 ⟨y / t, div_mul_cancel₀ _ ht⟩
    · rwa [linearIndependent_unique_iff]
    · rw [Set.range_const, (h q hq).1]
section
variable (hA : ∀ p a, chi σ a ∈ regAt ξ p) (h2 : Module.finrank ℚ E = 2)
    (hω : ω - bar ω ≠ 0) (hdvd : ∀ a, ω - bar ω ∣ a - bar a) (L : Lat ξ Ω) (HL : Lat ξ (Ω × Module.Dual Ω Ω))
    (hloc : ∀ p : Cpt ξ, ∃ U : X.Opens, p.1 ∈ U ∧ ∃ t : Ω, t ≠ 0 ∧ ∀ q : Cpt ξ, q.1 ∈ U →
      L q = Submodule.span (regAt ξ q) {t} ∧ HL q = latH (regAt ξ q) (chi σ (ω - bar ω)) t)
end
example : IsAdapted (scal (Ω × Module.Dual Ω Ω) (chi σ)) σ (p := 1) (q := 1) (fun _ => 1) (fun _ => 1)
      ![(1, 0), (0, LinearMap.id)] ∧
    ¬ IsAdapted (scal (Ω × Module.Dual Ω Ω) (chi σ)) σ (p := 1) (q := 1) (fun _ => 1) (fun _ => 1)
      ![(0, LinearMap.id), (1, 0)] := by
  refine ⟨⟨fun _ => HT.LatBasic.mem_eigSp.2 fun a => rfl, fun i => ?_, fun j => ?_⟩, fun h => ?_⟩
  · fin_cases i
    rfl
  · fin_cases j
    exact ⟨rfl, fun j' => by fin_cases j'; rfl⟩
  · exact zero_ne_one (h.2.1 0)
end General
section Split
variable {Ω : Type} [Field Ω] {X : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ X}
end Split
section Gauss
abbrev Ki : Type := CyclotomicField 4 ℚ
theorem cyc : IsCyclotomicExtension {4} ℚ Ki := CyclotomicField.isCyclotomicExtension 4 ℚ
attribute [local instance] cyc
theorem cm : IsCMField Ki := IsCyclotomicExtension.Rat.isCMField Ki (S := {4}) ⟨4, rfl, by norm_num⟩
attribute [local instance] cm
def cj : 𝓞 Ki ≃+* 𝓞 Ki := (IsCMField.ringOfIntegersComplexConj Ki).toRingEquiv
attribute [local instance] MvPolynomial.gradedAlgebra
end Gauss
end HodgeInh
end GlobalTheory.CompanionTheory.Ar.Flat


