-- Prove2me | solution 1 for WeilConjectures.Etale.chart_chain_lemma
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:23:36.866328+00:00
-- url     : https://prove2.me/submissions/78f60f76-740f-45ae-8daf-0aaa74cb295c

import Mathlib
import Theorems.hex_3f.hex_b7.Thm_WeilConjectures_PoincareDuality_TraceFK_regularParameterSystems_exchange
import Theorems.hex_3f.hex_ce.Thm_WeilConjectures_Etale_centeredChart_regular
import Theorems.hex_15.hex_9e.Thm_WeilConjectures_Etale_exists_away_charts_good
import Theorems.hex_9c.hex_0f.Thm_WeilConjectures_Etale_exists_away_lifts_prescribed
import Theorems.hex_df.hex_ed.Thm_WeilConjectures_Etale_exists_centered_chain

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chart_chain_lemma`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing RingTheory.Sequence
open WeilConjectures.PoincareDuality.TraceFK (RegularParameterStep regularParameterSystems_exchange chartAwayToStalk)

namespace WeilConjectures.Etale

private theorem chartGood_map {K : Type} [Field K] {B B' : Type} [CommRing B] [CommRing B'] [Algebra K B]
    [Algebra K B'] {d : ℕ} (φ : B →ₐ[K] B') [IsOpenImmersion (Spec.map (CommRingCat.ofHom φ.toRingHom))]
    {h : MvPolynomial (Fin d) K →ₐ[K] B} (hh : ChartGood h) : ChartGood (φ.comp h) := by
  obtain ⟨h1, h2, h3⟩ := hh
  have e : Spec.map (CommRingCat.ofHom (φ.comp h).toRingHom) =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map (CommRingCat.ofHom h.toRingHom) := by
    rw [← Spec.map_comp]; rfl
  refine ⟨?_, ?_, ?_⟩ <;> rw [e] <;> infer_instance

private theorem chartChain_map {K : Type} [Field K] {B B' : Type} [CommRing B] [CommRing B'] [Algebra K B]
    [Algebra K B'] {d : ℕ} (φ : B →ₐ[K] B') [IsOpenImmersion (Spec.map (CommRingCat.ofHom φ.toRingHom))]
    {h h' : MvPolynomial (Fin d) K →ₐ[K] B} (hc : ChartChain h h') : ChartChain (φ.comp h) (φ.comp h') := by
  refine Relation.ReflTransGen.lift (φ.comp ·) (fun a b hab => ?_) _ _ hc
  obtain ⟨ha, hb, i, hi⟩ := hab
  exact ⟨chartGood_map φ ha, chartGood_map φ hb, i, fun j hj => by simp [hi j hj]⟩

private theorem chartChain_symm {K : Type} [Field K] {B : Type} [CommRing B] [Algebra K B] {d : ℕ}
    {h h' : MvPolynomial (Fin d) K →ₐ[K] B} (hc : ChartChain h h') : ChartChain h' h := by
  induction hc with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨ha, hb, i, hi⟩ := hbc
    exact Relation.ReflTransGen.head ⟨hb, ha, i, fun j hj => (hi j hj).symm⟩ ih

private theorem regularStep_coords {R : Type} [CommRing R] {s t : List R} (h : RegularParameterStep R s t) :
    s.length = t.length ∧ ∃ i < s.length, ∀ j, j ≠ i → s.getD j 0 = t.getD j 0 := by
  cases h with
  | replace before after a b ha hb =>
    refine ⟨by simp, before.length, by simp, fun j hj => ?_⟩
    rcases lt_trichotomy j before.length with h | h | h
    · rw [List.getD_append _ _ _ _ h, List.getD_append _ _ _ _ h]
    · exact absurd h hj
    · rw [List.getD_append_right _ _ _ _ h.le, List.getD_append_right _ _ _ _ h.le]
      obtain ⟨k, hk⟩ : ∃ k, j - before.length = k + 1 := ⟨j - before.length - 1, by omega⟩
      rw [hk]; simp

private theorem regularStep_right {R : Type} [CommRing R] {s t : List R} (h : RegularParameterStep R s t) :
    IsRegular R t := by
  cases h with
  | replace before after a b ha hb => exact hb

set_option backward.isDefEq.respectTransparency.types false in

/-- Two quasi-finite flat charts of a smooth algebra are locally joined by a chain of charts differing in one coordinate -/
theorem _root_.solution (K : Type) [Field K] [IsAlgClosed K] {B : Type} [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (d : ℕ) [SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap K B)))]
    (f g : MvPolynomial (Fin d) K →ₐ[K] B) (hf : ChartGood f) (hg : ChartGood g)
    (q : PrimeSpectrum B) (hq : IsClosed ({q} : Set (PrimeSpectrum B))) :
    ∃ (B' : Type) (_ : CommRing B') (_ : Algebra K B') (_ : Algebra B B') (_ : IsScalarTower K B B'),
      IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B B'))) ∧
      (∃ q' : PrimeSpectrum B', q'.comap (algebraMap B B') = q) ∧ Algebra.FiniteType K B' ∧
      ChartChain ((IsScalarTower.toAlgHom K B B').comp f) ((IsScalarTower.toAlgHom K B B').comp g) := by
  classical
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  let Lq := Localization.AtPrime q.asIdeal

  obtain ⟨f', hff', hf'g, hf'z⟩ := exists_centered_chain f hf q hq
  obtain ⟨g', hgg', hg'g, hg'z⟩ := exists_centered_chain g hg q hq

  obtain ⟨ha, hdq⟩ := centeredChart_regular K d f' hf'g.1 q hq hf'z
  obtain ⟨hb, -⟩ := centeredChart_regular K d g' hg'g.1 q hq hg'z
  let la : List Lq := List.ofFn (fun i : Fin d ↦ algebraMap B Lq (f' (MvPolynomial.X i)))
  let lb : List Lq := List.ofFn (fun i : Fin d ↦ algebraMap B Lq (g' (MvPolynomial.X i)))

  have hex := regularParameterSystems_exchange hdq ha hb (by simp) (by simp)
  obtain ⟨l, hch, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen hex
  let Lc : List (List Lq) := la :: l
  have hmem : ∀ L ∈ Lc, IsRegular Lq L ∧ L.length = d ∧ ∀ x ∈ L, x ∈ maximalIdeal Lq := by
    refine List.IsChain.induction _ Lc hch (fun x y hxy hx => ?_) (fun _ => ?_)
    · obtain ⟨hst, -, hrad⟩ := hxy
      refine ⟨regularStep_right hst, (regularStep_coords hst).1 ▸ hx.2.1, fun z hz => ?_⟩
      rw [← hrad]
      exact Ideal.le_radical (Ideal.subset_span hz)
    · show IsRegular Lq la ∧ la.length = d ∧ ∀ x ∈ la, x ∈ maximalIdeal Lq
      refine ⟨ha, by simp [la], fun z hz => ?_⟩
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff Lq q.asIdeal _).mpr (hf'z i)
  have hla : la ∈ Lc := List.mem_cons_self
  have hlb : lb ∈ Lc := by
    have h := List.getLast_mem (List.cons_ne_nil la l)
    rw [hlast] at h; exact h
  let S : Finset (List Lq) := Lc.toFinset

  let ι := (Fin 2 ⊕ S) × Fin d
  let u : ι → Lq := fun x => match x.1 with
    | Sum.inl 0 => algebraMap B Lq (f' (MvPolynomial.X x.2))
    | Sum.inl 1 => algebraMap B Lq (g' (MvPolynomial.X x.2))
    | Sum.inr L => (L : List Lq).getD x.2 0
  let a : ι → B := fun x => match x.1 with
    | Sum.inl 0 => f' (MvPolynomial.X x.2)
    | Sum.inl 1 => g' (MvPolynomial.X x.2)
    | Sum.inr _ => 0
  have hpre : ∀ x : ι, x.1.isLeft → algebraMap B Lq (a x) = u x := by
    rintro ⟨e, j⟩ he
    rcases e with e | e
    · fin_cases e <;> rfl
    · simp at he
  obtain ⟨s, hs, v, hvg, hveq, hvp⟩ := exists_away_lifts_prescribed q u (fun x => x.1.isLeft) a hpre
  let Bs := Localization.Away s

  let χ : S → (MvPolynomial (Fin d) K →ₐ[K] Bs) := fun L => MvPolynomial.aeval (fun j => v (Sum.inr L, j))
  have hχ (L : S) (j : Fin d) : χ L (MvPolynomial.X j) = v (Sum.inr L, j) := MvPolynomial.aeval_X _ _
  let La : S := ⟨la, List.mem_toFinset.mpr hla⟩
  let Lb : S := ⟨lb, List.mem_toFinset.mpr hlb⟩
  have hendA : χ La = (IsScalarTower.toAlgHom K B Bs).comp f' := by
    apply MvPolynomial.algHom_ext; intro j
    rw [hχ]
    have e1 : v (Sum.inr La, j) = v (Sum.inl 0, j) := hveq _ _ (by simp [u, La, la])
    rw [e1, hvp (Sum.inl 0, j) (by simp)]
    rfl
  have hendB : χ Lb = (IsScalarTower.toAlgHom K B Bs).comp g' := by
    apply MvPolynomial.algHom_ext; intro j
    rw [hχ]
    have e1 : v (Sum.inr Lb, j) = v (Sum.inl 1, j) := hveq _ _ (by simp [u, Lb, lb])
    rw [e1, hvp (Sum.inl 1, j) (by simp)]
    rfl

  have hmax : q.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).mp hq
  have hdisj : Disjoint ((Submonoid.powers s : Submonoid B) : Set B) q.asIdeal := by
    rw [Set.disjoint_left]
    rintro x ⟨n, rfl⟩ hx
    exact hs (q.isPrime.mem_of_pow_mem n hx)
  have hq'p := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers s) Bs q.asIdeal q.isPrime hdisj
  let q' : PrimeSpectrum Bs := ⟨Ideal.map (algebraMap B Bs) q.asIdeal, hq'p⟩
  have hcomap : q'.asIdeal.comap (algebraMap B Bs) = q.asIdeal :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers s) Bs q.isPrime hdisj
  have hq'c : IsClosed ({q'} : Set (PrimeSpectrum Bs)) := by
    rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal]
    have : (q'.asIdeal.under B).IsMaximal := by
      change (q'.asIdeal.comap (algebraMap B Bs)).IsMaximal
      rw [hcomap]; exact hmax
    exact Ideal.IsMaximal.of_isLocalization_of_disjoint (M := Submonoid.powers s)

  have : Algebra.FiniteType B Bs := IsLocalization.finiteType_of_monoid_fg (Submonoid.powers s) Bs
  have : Algebra.FiniteType K Bs := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  have eK : Spec.map (CommRingCat.ofHom (algebraMap K Bs)) =
      Spec.map (CommRingCat.ofHom (algebraMap B Bs)) ≫ Spec.map (CommRingCat.ofHom (algebraMap K B)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B Bs))) := IsOpenImmersion.of_isLocalization s
  have : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap K Bs))) := by
    rw [eK]
    simpa only [Nat.zero_add] using (inferInstance : SmoothOfRelativeDimension (0 + d)
      (Spec.map (CommRingCat.ofHom (algebraMap B Bs)) ≫ Spec.map (CommRingCat.ofHom (algebraMap K B))))

  let Lq' := Localization.AtPrime q'.asIdeal
  have hM : (q'.asIdeal.comap (algebraMap B Bs)).primeCompl = q.asIdeal.primeCompl := by
    ext x; simp only [Ideal.mem_primeCompl_iff, hcomap]
  have : IsLocalization q.asIdeal.primeCompl Lq' :=
    hM ▸ (inferInstance : IsLocalization.AtPrime Lq' (q'.asIdeal.comap (algebraMap B Bs)))
  let e : Lq ≃ₐ[B] Lq' := IsLocalization.algEquiv q.asIdeal.primeCompl Lq Lq'
  have he : ∀ x : Bs, e (chartAwayToStalk q s hs x) = algebraMap Bs Lq' x := by
    have h : (e.toRingHom.comp (chartAwayToStalk q s hs)) = algebraMap Bs Lq' := by
      apply IsLocalization.ringHom_ext (Submonoid.powers s)
      ext b
      simp only [RingHom.comp_apply]
      rw [show chartAwayToStalk q s hs (algebraMap B Bs b) = algebraMap B Lq b from IsLocalization.lift_eq _ b]
      change e (algebraMap B Lq b) = algebraMap Bs Lq' (algebraMap B Bs b)
      rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply B Bs Lq']
    intro x; exact congrArg (fun φ => φ x) h
  have hentry : ∀ (L : S) (j : Fin d), (L : List Lq).getD j 0 ∈ (L : List Lq) := by
    intro L j
    have hl := (hmem L (List.mem_toFinset.mp L.2)).2.1
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have hz' : ∀ (L : S) (j : Fin d), χ L (MvPolynomial.X j) ∈ q'.asIdeal := by
    intro L j
    rw [hχ, ← IsLocalization.AtPrime.to_map_mem_maximal_iff Lq' q'.asIdeal, ← he, hvg]
    have hm := (hmem L (List.mem_toFinset.mp L.2)).2.2 _ (hentry L j)
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hm ⊢
    exact fun hu => hm ((isUnit_map_iff e _).mp hu)
  have hofFn : ∀ (L : S), List.ofFn (fun j : Fin d ↦ (L : List Lq).getD j 0) = (L : List Lq) := by
    intro L
    have hl := (hmem L (List.mem_toFinset.mp L.2)).2.1
    apply List.ext_getElem (by simp [hl])
    intro n h1 h2
    simp only [List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ h2
  have hreg' : ∀ L : S, IsRegular Lq'
      (List.ofFn (fun j : Fin d ↦ algebraMap Bs Lq' (χ L (MvPolynomial.X j)))) := by
    intro L
    have hr := (hmem L (List.mem_toFinset.mp L.2)).1
    have hlist : List.ofFn (fun j : Fin d ↦ algebraMap Bs Lq' (χ L (MvPolynomial.X j))) =
        (L : List Lq).map e.toRingEquiv := by
      rw [← hofFn L, List.map_ofFn]
      congr 1; funext j
      simp only [Function.comp_apply, hχ, ← he, hvg]
      rfl
    rw [hlist]
    let σ : Lq ≃+* Lq' := e.toRingEquiv
    have := RingHomInvPair.of_ringEquiv σ
    have := RingHomInvPair.symm (σ : Lq →+* Lq') (σ.symm : Lq' →+* Lq)
    exact (σ.toSemilinearEquiv.isRegular_congr' (L : List Lq)).mp hr

  obtain ⟨t, ht, hgood⟩ := exists_away_charts_good K d χ q' hq'c hz' hreg'
  let B' := Localization.Away t
  let φ : Bs →ₐ[K] B' := IsScalarTower.toAlgHom K Bs B'
  let ψ : B →ₐ[K] B' := IsScalarTower.toAlgHom K B B'
  have hψ : ψ = φ.comp (IsScalarTower.toAlgHom K B Bs) := by
    ext x; exact IsScalarTower.algebraMap_apply B Bs B' x
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap Bs B'))) := IsOpenImmersion.of_isLocalization t
  have eB : Spec.map (CommRingCat.ofHom (algebraMap B B')) =
      Spec.map (CommRingCat.ofHom (algebraMap Bs B')) ≫ Spec.map (CommRingCat.ofHom (algebraMap B Bs)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have hoB : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B B'))) := by rw [eB]; infer_instance
  have hoψ : IsOpenImmersion (Spec.map (CommRingCat.ofHom ψ.toRingHom)) := hoB

  have hdisj' : Disjoint ((Submonoid.powers t : Submonoid Bs) : Set Bs) q'.asIdeal := by
    rw [Set.disjoint_left]
    rintro x ⟨n, rfl⟩ hx
    exact ht (q'.isPrime.mem_of_pow_mem n hx)
  have hq''p := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers t) B' q'.asIdeal q'.isPrime hdisj'
  let q'' : PrimeSpectrum B' := ⟨Ideal.map (algebraMap Bs B') q'.asIdeal, hq''p⟩
  have hq'' : q''.comap (algebraMap B B') = q := by
    ext1
    change Ideal.comap (algebraMap B B') (Ideal.map (algebraMap Bs B') q'.asIdeal) = q.asIdeal
    rw [IsScalarTower.algebraMap_eq B Bs B', ← Ideal.comap_comap,
      show Ideal.comap (algebraMap Bs B') (Ideal.map (algebraMap Bs B') q'.asIdeal) = q'.asIdeal from
        IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers t) B' q'.isPrime hdisj', hcomap]
  have : Algebra.FiniteType Bs B' := IsLocalization.finiteType_of_monoid_fg (Submonoid.powers t) B'
  have hft : Algebra.FiniteType K B' := Algebra.FiniteType.trans (S := Bs) inferInstance inferInstance

  let F : List Lq → (MvPolynomial (Fin d) K →ₐ[K] B') := fun L =>
    if h : L ∈ Lc then φ.comp (χ ⟨L, List.mem_toFinset.mpr h⟩) else φ.comp (χ La)
  have hF : ∀ (L : List Lq) (h : L ∈ Lc), F L = φ.comp (χ ⟨L, List.mem_toFinset.mpr h⟩) :=
    fun L h => dif_pos h
  have hch' : List.IsChain (fun x y => x ∈ Lc ∧ y ∈ Lc ∧
      (RegularParameterStep Lq x y ∧ (Ideal.ofList x).radical = maximalIdeal Lq ∧
        (Ideal.ofList y).radical = maximalIdeal Lq)) Lc := List.IsChain.iff_mem.mp hch
  have hrt := List.relationReflTransGen_of_exists_isChain Lc hch' (List.cons_ne_nil la l)
  have hlast' : Lc.getLast (List.cons_ne_nil la l) = lb := hlast
  rw [hlast'] at hrt
  have hmid : ChartChain (F la) (F lb) := by
    refine Relation.ReflTransGen.lift F (fun x y hxy => ?_) _ _ hrt
    obtain ⟨hx, hy, hst, -, -⟩ := hxy
    obtain ⟨hlen, i, hi, hcoord⟩ := regularStep_coords hst
    have hxl := (hmem x hx).2.1
    show ChartStep (F x) (F y)
    rw [hF x hx, hF y hy]
    refine ⟨hgood _, hgood _, ⟨i, by omega⟩, fun j hj => ?_⟩
    have hj' : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
    have hv : v (Sum.inr ⟨x, List.mem_toFinset.mpr hx⟩, j) = v (Sum.inr ⟨y, List.mem_toFinset.mpr hy⟩, j) :=
      hveq _ _ (by simp only [u]; exact hcoord j hj')
    simp only [AlgHom.comp_apply, hχ, hv]
  have hFa : F la = ψ.comp f' := by rw [hF la hla, hψ, AlgHom.comp_assoc, ← hendA]
  have hFb : F lb = ψ.comp g' := by rw [hF lb hlb, hψ, AlgHom.comp_assoc, ← hendB]
  rw [hFa, hFb] at hmid
  refine ⟨B', inferInstance, inferInstance, inferInstance, inferInstance, hoB, ⟨q'', hq''⟩, hft, ?_⟩
  exact (chartChain_map ψ hff').trans (hmid.trans (chartChain_symm (chartChain_map ψ hgg')))

end WeilConjectures.Etale
end

end
