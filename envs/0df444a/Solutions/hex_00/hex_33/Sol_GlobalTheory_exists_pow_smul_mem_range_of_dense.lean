-- Prove2me | solution 1 for GlobalTheory.exists_pow_smul_mem_range_of_dense
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:00:35.351749+00:00
-- url     : https://prove2.me/submissions/2289c7ea-aabc-4385-9bf6-6e928f864a5f

import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Mathlib
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule TensorProduct
open GlobalTheory
open GenericFreeness

namespace GF
universe u v
open GlobalTheory.GenericFreeness
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

lemma mono {a b : R} {P Q : Submodule R M} (h : HasBasisAway a P Q) : HasBasisAway (a * b) P Q := by
  obtain ⟨s, h1, h2, h3⟩ := h
  refine ⟨s, h1, h2, fun m hm => ?_⟩
  obtain ⟨n, hn⟩ := h3 m hm
  refine ⟨n, ?_⟩
  rw [mul_pow, mul_comm, mul_smul]
  exact Submodule.smul_mem _ _ hn

lemma trans {a : R} {P Q Q' : Submodule R M} (hPQ : P ≤ Q) (hQ : Q ≤ Q') {s t : Set M}
    (hs : IsBasisAway a P Q s) (ht : IsBasisAway a Q Q' t) : IsBasisAway a P Q' (s ∪ t) := by
  obtain ⟨s1, s2, s3⟩ := hs
  obtain ⟨t1, t2, t3⟩ := ht
  refine ⟨Set.union_subset (s1.trans hQ) t1, ?_, fun m hm => ?_⟩
  · have key : LinearIndepOn R (Submodule.factor hPQ ∘ P.mkQ) t := by
      have : Submodule.factor hPQ ∘ P.mkQ = Q.mkQ := by funext x; rfl
      rw [this]; exact t2
    refine LinearIndepOn.union_of_quotient s2 ?_
    have hle : Submodule.span R (P.mkQ '' s) ≤ Submodule.map P.mkQ Q := by
      rw [Submodule.span_le]; rintro _ ⟨x, hx, rfl⟩; exact ⟨x, s1 hx, rfl⟩
    have g : ∃ g : ((M ⧸ P) ⧸ Submodule.span R (P.mkQ '' s)) →ₗ[R] M ⧸ Q, ∀ x : M, g (Submodule.Quotient.mk (P.mkQ x)) = Q.mkQ x := by
      refine ⟨Submodule.liftQ _ (Submodule.factor hPQ) ?_, fun x => rfl⟩
      refine hle.trans ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [LinearMap.mem_ker]
      exact (Submodule.Quotient.mk_eq_zero Q).mpr hx
    obtain ⟨g, hg⟩ := g
    refine LinearIndependent.of_comp g ?_
    have e : (g ∘ ((Submodule.span R (P.mkQ '' s)).mkQ ∘ P.mkQ) ∘ ((↑) : t → M)) = Q.mkQ ∘ ((↑) : t → M) := by
      funext x; exact hg _
    show LinearIndependent R (g ∘ ((Submodule.span R (P.mkQ '' s)).mkQ ∘ P.mkQ) ∘ ((↑) : t → M))
    rw [e]; exact t2
  · obtain ⟨n, hn⟩ := t3 m hm
    obtain ⟨q, hq, y, hy, e⟩ := Submodule.mem_sup.1 hn
    obtain ⟨k, hk⟩ := s3 q hq
    refine ⟨k + n, ?_⟩
    rw [pow_add, mul_smul, ← e, smul_add]
    refine add_mem ?_ ?_
    · exact SetLike.le_def.mp (sup_le_sup_left (Submodule.span_mono (R := R) (M := M) (Set.subset_union_left (s := s) (t := t))) P) hk
    · exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.span_mono Set.subset_union_right hy))

lemma trans' {a : R} {P Q Q' : Submodule R M} (hPQ : P ≤ Q) (hQ : Q ≤ Q')
    (hs : HasBasisAway a P Q) (ht : HasBasisAway a Q Q') : HasBasisAway a P Q' := by
  obtain ⟨s, hs⟩ := hs
  obtain ⟨t, ht⟩ := ht
  exact ⟨_, trans hPQ hQ hs ht⟩

lemma isup {a : R} (F : ℕ → Submodule R M) (hF : Monotone F)
    (h : ∀ d, HasBasisAway a (F d) (F (d + 1))) : HasBasisAway a (F 0) (⨆ d, F d) := by
  classical
  choose t ht using h
  let S : ℕ → Set M := fun d => Nat.rec ∅ (fun i Si => Si ∪ t i) d
  have hS : ∀ d, IsBasisAway a (F 0) (F d) (S d) := by
    intro d
    induction d with
    | zero =>
      refine ⟨Set.empty_subset _, linearIndepOn_empty _ _, fun m hm => ⟨0, ?_⟩⟩
      simpa using Submodule.mem_sup_left hm
    | succ d ih => exact trans (hF (Nat.zero_le d)) (hF (Nat.le_succ d)) ih (ht d)
  have hm : Monotone S := monotone_nat_of_le_succ fun d => Set.subset_union_left
  refine ⟨⋃ d, S d, ?_, ?_, fun m hmm => ?_⟩
  · exact Set.iUnion_subset fun d => (hS d).1.trans (le_iSup F d)
  · exact linearIndepOn_iUnion_of_directed hm.directed_le fun d => (hS d).2.1
  · obtain ⟨d, hd⟩ := (Submodule.mem_iSup_of_directed F hF.directed_le).1 hmm
    obtain ⟨n, hn⟩ := (hS d).2.2 m hd
    exact ⟨n, SetLike.le_def.mp (sup_le_sup_left (Submodule.span_mono (Set.subset_iUnion S d)) (F 0)) hn⟩

lemma finmod {R : Type*} [CommRing R] [IsDomain R] (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ a : R, a ≠ 0 ∧ HasBasisAway a (⊥ : Submodule R M) ⊤ := by
  classical
  obtain ⟨G, hG⟩ := (Module.Finite.fg_top : (⊤ : Submodule R M).FG)
  obtain ⟨s, hsub, hmax⟩ : ∃ s : Finset M, s ⊆ G ∧ (LinearIndepOn R id (s : Set M) ∧ ∀ g ∈ G, ∃ r : R, r ≠ 0 ∧ r • g ∈ Submodule.span R (s : Set M)) := by
    have hne : (G.powerset.filter fun s : Finset M => LinearIndepOn R id (s : Set M)).Nonempty :=
      ⟨∅, by simp⟩
    obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image _ Finset.card hne
    rw [Finset.mem_filter, Finset.mem_powerset] at hs
    refine ⟨s, hs.1, hs.2, fun g hg => ?_⟩
    by_cases hgs : g ∈ s
    · exact ⟨1, one_ne_zero, by rw [one_smul]; exact Submodule.subset_span hgs⟩
    by_contra hc
    have hind : LinearIndepOn R id (insert g (s : Set M)) := by
      rw [Set.insert_eq, Set.union_comm]
      refine LinearIndepOn.union_of_quotient hs.2 ?_
      show LinearIndependent R (fun x : ({g} : Set M) => (Submodule.span R (id '' (s : Set M))).mkQ (id x.1))
      rw [Fintype.linearIndependent_iff]
      intro c hcc i
      have hi : i = ⟨g, rfl⟩ := Subtype.ext i.2
      have hu : (Finset.univ : Finset ({g} : Set M)) = {⟨g, rfl⟩} := by
        ext x; simp
      rw [hu, Finset.sum_singleton, Set.image_id] at hcc
      rw [hi]
      by_contra h0
      refine hc ⟨_, h0, ?_⟩
      exact (Submodule.Quotient.mk_eq_zero _).mp hcc
    have := hmax (insert g s) (by
      rw [Finset.mem_filter, Finset.mem_powerset, Finset.coe_insert]
      exact ⟨Finset.insert_subset hg hs.1, hind⟩)
    rw [Finset.card_insert_of_notMem hgs] at this
    omega
  obtain ⟨hi, hr⟩ := hmax
  choose! r hr0 hrm using hr
  set a := ∏ g ∈ G, r g with ha
  refine ⟨a, Finset.prod_ne_zero_iff.mpr hr0, (s : Set M), Set.subset_univ _, ?_, fun m _ => ⟨1, ?_⟩⟩
  · refine LinearIndependent.map' hi (⊥ : Submodule R M).mkQ ?_
    exact Submodule.ker_mkQ _
  · rw [pow_one, bot_sup_eq]
    have : ∀ x ∈ Submodule.span R (G : Set M), a • x ∈ Submodule.span R (s : Set M) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem g hg =>
        rw [ha, ← Finset.prod_erase_mul G r hg, mul_smul]
        exact Submodule.smul_mem _ _ (hrm g hg)
      | zero => simp
      | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
      | smul c x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx
    exact this m (by rw [hG]; trivial)

lemma quo {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {a : R} (P : Submodule R M) {X : Type*} [AddCommGroup X] [Module R X]
    (π : M →ₗ[R] X) (hπ : Function.Surjective π) (hk : LinearMap.ker π = P) (h : HasBasisAway a (⊥ : Submodule R X) ⊤) :
    HasBasisAway a P ⊤ := by
  obtain ⟨s, _, h2, h3⟩ := h
  have hs : ∀ x : s, ∃ m, π m = x.1 := fun x => hπ _
  choose g hg using hs
  refine ⟨Set.range g, Set.subset_univ _, ?_, fun m _ => ?_⟩
  · have hP : P ≤ LinearMap.ker π := hk.ge
    have hinj : Function.Injective g := fun x y e => Subtype.ext (by rw [← hg x, ← hg y, e])
    rw [linearIndepOn_range_iff hinj]
    refine LinearIndependent.of_comp (P.liftQ π hP) ?_
    have : (P.liftQ π hP) ∘ (P.mkQ ∘ g) = (⊥ : Submodule R X).liftQ LinearMap.id bot_le ∘ ((⊥ : Submodule R X).mkQ ∘ ((↑) : s → X)) := by
      funext x
      change π (g x) = x.1
      exact hg x
    rw [this]
    refine LinearIndependent.map' h2 _ ?_
    rw [Submodule.ker_liftQ_eq_bot]
    rw [LinearMap.ker_id]
  · obtain ⟨n, hn⟩ := h3 (π m) trivial
    rw [bot_sup_eq] at hn
    have hr : Submodule.span R s = Submodule.map π (Submodule.span R (Set.range g)) := by
      rw [Submodule.map_span]
      congr 1
      ext x
      constructor
      · intro hx; exact ⟨g ⟨x, hx⟩, ⟨_, rfl⟩, hg _⟩
      · rintro ⟨_, ⟨y, rfl⟩, rfl⟩; rw [hg]; exact y.2
    rw [hr, ← map_smul] at hn
    obtain ⟨y, hy, e⟩ := hn
    refine ⟨n, Submodule.mem_sup.2 ⟨a^n • m - y, ?_, y, hy, sub_add_cancel _ _⟩⟩
    rw [← hk, LinearMap.mem_ker, map_sub, e, sub_self]

lemma step {R : Type*} [CommRing R] [IsDomain R] {A : Type*} [CommRing A] [Algebra R A] {B : Type*} {T : Type*} [CommRing B] [CommRing T] [Algebra A B]
    [Algebra A T] [Algebra B T] [IsScalarTower A B T] [IsNoetherianRing B] (t : T)
    (ht : Algebra.adjoin B {t} = ⊤) (H : QuotientsFreeAway.{_, v} R A B) :
    QuotientsFreeAway.{_, v} R A T := by
  classical
  intro M _ _ _ _ _ _ _ N hN
  letI : Module B M := Module.compHom M (algebraMap B T)
  letI : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  haveI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower R B M := ⟨fun x b m => by
    change algebraMap B T (x • b) • m = x • (algebraMap B T b • m)
    rw [← algebraMap_smul A x b, ← algebraMap_smul A x (algebraMap B T b • m), Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A B T, mul_smul, algebraMap_smul]⟩
  haveI : IsScalarTower B T M := ⟨fun b c m => by
    change (b • c) • m = algebraMap B T b • c • m
    rw [Algebra.smul_def, mul_smul]⟩
  haveI : IsScalarTower A B M := ⟨fun x b m => by
    change algebraMap B T (x • b) • m = x • (algebraMap B T b • m)
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A B T, mul_smul, algebraMap_smul]⟩
  obtain ⟨gm, hgm⟩ := (Module.Finite.fg_top : (⊤ : Submodule T M).FG)
  obtain ⟨gn, hgn⟩ := hN
  set G : Submodule B M := Submodule.span B ((gm ∪ gn : Finset M) : Set M) with hG
  have hGfg : G.FG := ⟨_, rfl⟩
  haveI : Module.Finite B G := Module.Finite.iff_fg.2 hGfg
  haveI : IsNoetherian B G := isNoetherian_of_isNoetherianRing_of_finite B G
  have hNG : ∀ x ∈ N, x ∈ G := by
    intro x hx
    have : N ≤ G.restrictScalars A := by
      rw [← hgn, Submodule.span_le]
      intro y hy
      exact Submodule.subset_span (Finset.mem_union_right _ hy)
    exact this hx
  let τ : Module.End B M :=
    { toFun := fun m => t • m
      map_add' := fun x y => smul_add _ _ _
      map_smul' := fun b m => by
        change t • (algebraMap B T b • m) = algebraMap B T b • (t • m)
        rw [smul_comm] }
  let F : ℕ → Submodule B M := fun d => Nat.rec G (fun i Fi => Fi ⊔ G.map (τ ^ (i+1))) d
  have Fs : ∀ d, F (d+1) = F d ⊔ G.map (τ ^ (d+1)) := fun d => rfl
  have Fmono : Monotone F := monotone_nat_of_le_succ fun d => le_sup_left
  have GF : ∀ d, G.map (τ ^ d) ≤ F d := by
    intro d
    cases d with
    | zero => rintro _ ⟨x, hx, rfl⟩; exact hx
    | succ d => exact le_sup_right
  have τF : ∀ d, (F d).map τ ≤ F (d+1) := by
    intro d
    induction d with
    | zero =>
      rw [Fs]
      refine le_trans ?_ le_sup_right
      rw [zero_add, pow_one]
      exact le_rfl
    | succ d ih =>
      rw [Fs d, Submodule.map_sup]
      refine sup_le (ih.trans (Fmono (Nat.le_succ (d+1)))) ?_
      rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← pow_succ']
      exact GF _
  -- top
  have htop : ∀ m : M, ∃ d, m ∈ F d := by
    set U : Submodule B M := ⨆ d, F d with hU
    have hUτ : ∀ m ∈ U, t • m ∈ U := by
      intro m hm
      obtain ⟨d, hd⟩ := (Submodule.mem_iSup_of_directed F Fmono.directed_le).1 hm
      exact Submodule.mem_iSup_of_mem (d+1) (τF d ⟨m, hd, rfl⟩)
    have hUT : ∀ c : T, ∀ m ∈ U, c • m ∈ U := by
      intro c
      have hc : c ∈ Algebra.adjoin B {t} := by rw [ht]; trivial
      induction hc using Algebra.adjoin_induction with
      | mem x hx =>
        rw [Set.mem_singleton_iff] at hx; subst hx; exact hUτ
      | algebraMap r => intro m hm; exact U.smul_mem r hm
      | add x y _ _ hx hy => intro m hm; rw [add_smul]; exact U.add_mem (hx m hm) (hy m hm)
      | mul x y _ _ hx hy => intro m hm; rw [mul_smul]; exact hx _ (hy m hm)
    let UT : Submodule T M := { U.toAddSubmonoid with smul_mem' := fun c m hm => hUT c m hm }
    have : (⊤ : Submodule T M) ≤ UT := by
      rw [← hgm, Submodule.span_le]
      intro y hy
      exact Submodule.mem_iSup_of_mem 0 (Submodule.subset_span (Finset.mem_union_left _ hy))
    intro m
    exact (Submodule.mem_iSup_of_directed F Fmono.directed_le).1 (this (Submodule.mem_top (x := m)) : m ∈ U)
  -- kernels
  let K : ℕ → Submodule B G := fun d => (F d).comap ((τ ^ (d+1)) ∘ₗ G.subtype)
  have Kmono : Monotone K := by
    refine monotone_nat_of_le_succ fun d => fun x hx => ?_
    change (τ ^ (d+1+1)) x.1 ∈ F (d+1)
    rw [pow_succ', Module.End.mul_apply]
    exact τF d ⟨_, hx, rfl⟩
  obtain ⟨d0, hd0⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian B G) ⟨K, Kmono⟩
  have hq : ∀ d, ∃ a : R, a ≠ 0 ∧ HasBasisAway a (⊥ : Submodule R (G ⧸ K d)) ⊤ := by
    intro d
    have := H (G ⧸ K d) ⊥ Submodule.fg_bot
    simpa using this
  choose aq haq0 haq using hq
  -- bottom piece
  have hbot : ∃ a : R, a ≠ 0 ∧ HasBasisAway a (N.restrictScalars R) ((G.restrictScalars A).restrictScalars R) := by
    set N' : Submodule A G := N.comap ((G.restrictScalars A).subtype) with hN'
    have hN'fg : N'.FG := by
      have hmap : N'.map ((G.restrictScalars A).subtype) = N := by
        refine Submodule.map_comap_eq_self ?_
        intro x hx
        exact ⟨⟨x, hNG x hx⟩, rfl⟩
      refine Submodule.fg_of_fg_map_injective ((G.restrictScalars A).subtype) (Submodule.injective_subtype _) ?_
      rw [hmap]; exact ⟨gn, hgn⟩
    obtain ⟨a, ha, s, _, h2, h3⟩ := H G N' hN'fg
    let ι : G →ₗ[R] M := (G.subtype).restrictScalars R
    have hι : Function.Injective ι := Subtype.val_injective
    have hc : N'.restrictScalars R = (N.restrictScalars R).comap ι := rfl
    refine ⟨a, ha, ι '' s, ?_, ?_, fun m hm => ?_⟩
    · rintro _ ⟨x, _, rfl⟩; exact x.2
    · apply LinearIndepOn.image_of_comp
      have hinj : LinearMap.ker (Submodule.mapQ (N'.restrictScalars R) (N.restrictScalars R) ι hc.le) = ⊥ := by
        rw [Submodule.mapQ, Submodule.ker_liftQ_eq_bot]
        rw [LinearMap.ker_comp, Submodule.ker_mkQ, ← hc]
      exact LinearIndependent.map' h2 _ hinj
    · obtain ⟨n, hn⟩ := h3 ⟨m, hm⟩ trivial
      obtain ⟨q, hq, y, hy, e⟩ := Submodule.mem_sup.1 hn
      refine ⟨n, Submodule.mem_sup.2 ⟨ι q, hq, ι y, ?_, ?_⟩⟩
      · rw [← Submodule.map_span]; exact Submodule.mem_map_of_mem hy
      · rw [← map_add, e, map_smul]; rfl
  obtain ⟨aN, haN0, haN⟩ := hbot
  set a := aN * ∏ d ∈ Finset.range (d0+1), aq d with ha
  have ha0 : a ≠ 0 := mul_ne_zero haN0 (Finset.prod_ne_zero_iff.mpr fun d _ => haq0 d)
  refine ⟨a, ha0, ?_⟩
  have hdiv : ∀ d ≤ d0, ∃ b, a = aq d * b := by
    intro d hd
    refine Dvd.dvd.mul_left (Finset.dvd_prod_of_mem aq (Finset.mem_range.2 (by omega))) aN
  let FR : ℕ → Submodule R M := fun d => ((F d).restrictScalars A).restrictScalars R
  have FRmono : Monotone FR := fun i j h x hx => Fmono h hx
  have hstep : ∀ d, HasBasisAway a (FR d) (FR (d+1)) := by
    intro d
    set e := min d d0 with he
    have hKe : K d = K e := by
      rcases le_total d d0 with h | h
      · rw [he, min_eq_left h]
      · rw [he, min_eq_right h]; exact (hd0 d h).symm
    let φ : G →ₗ[R] M := ((τ ^ (d+1)) ∘ₗ G.subtype).restrictScalars R
    have hcom : HasBasisAway a ((FR d).comap φ) ⊤ := by
      obtain ⟨b, hb⟩ := hdiv e (min_le_right _ _)
      rw [hb]
      refine mono ?_
      refine quo _ ((K d).mkQ.restrictScalars R) (Submodule.mkQ_surjective _) ?_ ?_
      · ext x
        rw [LinearMap.mem_ker]
        exact Submodule.Quotient.mk_eq_zero _
      · rw [hKe]; exact haq e
    have := hcom.map φ (FR d)
    have heq : FR d ⊔ LinearMap.range φ = FR (d+1) := by
      apply le_antisymm
      · refine sup_le (FRmono (Nat.le_succ d)) ?_
        rintro _ ⟨x, rfl⟩
        exact GF (d+1) ⟨x.1, x.2, rfl⟩
      · intro x hx
        change x ∈ F d ⊔ G.map (τ ^ (d+1)) at hx
        obtain ⟨y, hy, z, ⟨w, hw, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
        exact add_mem (Submodule.mem_sup_left hy) (Submodule.mem_sup_right ⟨⟨w, hw⟩, rfl⟩)
    rwa [heq] at this
  have h1 := isup FR FRmono hstep
  have htop' : (⨆ d, FR d) = ⊤ := by
    rw [eq_top_iff]
    intro m _
    obtain ⟨d, hd⟩ := htop m
    exact Submodule.mem_iSup_of_mem d hd
  rw [htop'] at h1
  have h0 : HasBasisAway a (N.restrictScalars R) (FR 0) := by
    have := mono (b := ∏ d ∈ Finset.range (d0+1), aq d) haN
    exact this
  exact trans' (fun x hx => hNG x hx) le_top h0 h1

lemma qfa.{w} {R : Type*} [CommRing R] [IsDomain R] {A : Type w} [CommRing A] [Algebra R A] [IsNoetherianRing A]
    (H : ∀ (M : Type v) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
      [Module.Finite A M], ∃ a : R, a ≠ 0 ∧ HasBasisAway a (⊥ : Submodule R M) ⊤)
    (T : Type u) [CommRing T] [Algebra A T] [hT : Algebra.FiniteType A T] :
    QuotientsFreeAway.{u, v} R A T := by
  have base : QuotientsFreeAway.{w, v} R A A := by
    intro M _ _ mA mT _ tAA _ N _
    obtain rfl : mT = mA := by
      refine Module.ext' _ _ fun x m => ?_
      have h := @IsScalarTower.smul_assoc A A M _ mT.toSMul mA.toSMul tAA x (1:A) m
      rw [smul_eq_mul, mul_one] at h
      rw [h]
      congr 1
      exact @one_smul A M _ mT.toMulAction m
    obtain ⟨a, ha, h⟩ := H (M ⧸ N)
    refine ⟨a, ha, quo _ (N.mkQ.restrictScalars R) (Submodule.mkQ_surjective _) ?_ h⟩
    ext x
    rw [LinearMap.mem_ker]
    exact Submodule.Quotient.mk_eq_zero _
  have trf : ∀ (Q : Type u) [CommRing Q] [Algebra A Q] (P : Type w) [CommRing P] [Algebra A P] (f : P →ₐ[A] Q), Function.Surjective f →
      QuotientsFreeAway.{w, v} R A P → QuotientsFreeAway.{u, v} R A Q := by
    intro Q _ _ P _ _ f hf hP M _ _ _ _ _ _ _ N hN
    letI : Module P M := Module.compHom M f.toRingHom
    haveI : IsScalarTower A P M := ⟨fun x p m => by
      change f (x • p) • m = x • (f p • m)
      rw [map_smul, smul_assoc]⟩
    haveI : Module.Finite P M := by
      obtain ⟨g, hg⟩ := (Module.Finite.fg_top : (⊤ : Submodule Q M).FG)
      refine ⟨⟨g, ?_⟩⟩
      let W : Submodule Q M :=
        { (Submodule.span P (g : Set M)).toAddSubmonoid with
          smul_mem' := fun c m hm => by
            obtain ⟨p, rfl⟩ := hf c
            exact (Submodule.span P (g : Set M)).smul_mem p hm }
      have : (⊤ : Submodule Q M) ≤ W := by
        rw [← hg, Submodule.span_le]
        exact fun y hy => Submodule.subset_span (R := P) hy
      rw [eq_top_iff]
      intro m _
      exact this (Submodule.mem_top (x := m))
    exact hP M N hN
  have trf' : ∀ (P Q : Type w) [CommRing P] [CommRing Q] [Algebra A P] [Algebra A Q] (f : P →ₐ[A] Q), Function.Surjective f →
      QuotientsFreeAway.{w, v} R A P → QuotientsFreeAway.{w, v} R A Q := by
    intro P Q _ _ _ _ f hf hP M _ _ _ _ _ _ _ N hN
    letI : Module P M := Module.compHom M f.toRingHom
    haveI : IsScalarTower A P M := ⟨fun x p m => by
      change f (x • p) • m = x • (f p • m)
      rw [map_smul, smul_assoc]⟩
    haveI : Module.Finite P M := by
      obtain ⟨g, hg⟩ := (Module.Finite.fg_top : (⊤ : Submodule Q M).FG)
      refine ⟨⟨g, ?_⟩⟩
      let W : Submodule Q M :=
        { (Submodule.span P (g : Set M)).toAddSubmonoid with
          smul_mem' := fun c m hm => by
            obtain ⟨p, rfl⟩ := hf c
            exact (Submodule.span P (g : Set M)).smul_mem p hm }
      have : (⊤ : Submodule Q M) ≤ W := by
        rw [← hg, Submodule.span_le]
        exact fun y hy => Submodule.subset_span (R := P) hy
      rw [eq_top_iff]
      intro m _
      exact this (Submodule.mem_top (x := m))
    exact hP M N hN
  have poly : ∀ n : ℕ, QuotientsFreeAway.{w, v} R A (MvPolynomial (Fin n) A) := by
    intro n
    induction n with
    | zero =>
      exact trf' A _ (MvPolynomial.isEmptyAlgEquiv A (Fin 0)).symm.toAlgHom (MvPolynomial.isEmptyAlgEquiv A (Fin 0)).symm.surjective base
    | succ n ih =>
      let f : MvPolynomial (Fin n) A →ₐ[A] MvPolynomial (Fin (n+1)) A := MvPolynomial.rename Fin.succ
      letI : Algebra (MvPolynomial (Fin n) A) (MvPolynomial (Fin (n+1)) A) := f.toRingHom.toAlgebra
      haveI : IsScalarTower A (MvPolynomial (Fin n) A) (MvPolynomial (Fin (n+1)) A) :=
        IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
      refine step (B := MvPolynomial (Fin n) A) (MvPolynomial.X 0) ?_ ih
      rw [eq_top_iff]
      intro p _
      induction p using MvPolynomial.induction_on with
      | C a =>
        have : (MvPolynomial.C a : MvPolynomial (Fin (n+1)) A) = algebraMap (MvPolynomial (Fin n) A) (MvPolynomial (Fin (n+1)) A) (MvPolynomial.C a) := by
          change _ = f (MvPolynomial.C a)
          simp [f]
        rw [this]; exact Subalgebra.algebraMap_mem _ _
      | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
      | mul_X p j hp =>
        refine mul_mem (hp trivial) ?_
        refine Fin.cases ?_ (fun i => ?_) j
        · exact Algebra.subset_adjoin rfl
        · have : (MvPolynomial.X i.succ : MvPolynomial (Fin (n+1)) A) = algebraMap (MvPolynomial (Fin n) A) (MvPolynomial (Fin (n+1)) A) (MvPolynomial.X i) := by
            change _ = f (MvPolynomial.X i)
            simp [f]
          rw [this]; exact Subalgebra.algebraMap_mem _ _
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 hT
  exact trf T (MvPolynomial (Fin n) A) f hf (poly n)

lemma finmod2 {R : Type*} [CommRing R] [IsDomain R] (M : Type*) [AddCommGroup M] (mR mA : Module R M)
    (e : mA = mR) (fin : @Module.Finite R M _ _ mA) :
    ∃ a : R, a ≠ 0 ∧ @HasBasisAway R _ M _ mR a ⊥ ⊤ := by
  subst e
  exact @finmod R _ _ M _ mA fin

lemma offt {R : Type*} [CommRing R] [IsDomain R] {A : Type*} [CommRing A] [Algebra R A] [IsNoetherianRing R] [Algebra.FiniteType R A]
    (M : Type v) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [Module.Finite A M] : ∃ a : R, a ≠ 0 ∧ HasBasisAway a (⊥ : Submodule R M) ⊤ := by
  have := qfa (R := R) (A := R) (fun M _ mR mA tw fin => finmod2 M mR mA (Module.ext' _ _ fun x m => by
    have h := tw.smul_assoc x (1:R) m
    simp only [smul_eq_mul, mul_one, one_smul] at h
    first
      | exact h
      | exact h.symm) fin) A
  have h := this M ⊥ Submodule.fg_bot
  simpa using h

lemma ofquot {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] (A₀ : Type u) [CommRing A₀] [Algebra R A₀]
    [Algebra.FiniteType R A₀] (A : Type u) [CommRing A] [Algebra A₀ A] [Algebra.FiniteType A₀ A]
    {M : Type v} [AddCommGroup M] [Module R M] [Module A₀ M] [Module A M] [IsScalarTower R A₀ M]
    [IsScalarTower A₀ A M] [Module.Finite A M] (N : Submodule A₀ M) (hN : N.FG) :
    ∃ a : R, a ≠ 0 ∧ HasBasisAway a (N.restrictScalars R) ⊤ := by
  haveI : IsNoetherianRing A₀ := Algebra.FiniteType.isNoetherianRing R A₀
  have := qfa (R := R) (A := A₀) (fun M _ _ _ _ _ => offt (A := A₀) M) A
  exact this M N hN

lemma coker {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] {A₀ : Type v} [CommRing A₀] [Algebra R A₀]
    [Algebra.FiniteType R A₀] {A : Type*} [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    (φ : A₀ →ₐ[R] A) :
    ∃ a : R, a ≠ 0 ∧ HasBasisAway a (⊥ : Submodule R (A ⧸ LinearMap.range φ.toLinearMap)) ⊤ := by
  letI : Algebra A₀ A := φ.toRingHom.toAlgebra
  haveI : IsScalarTower R A₀ A := IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  haveI : Algebra.FiniteType A₀ A := Algebra.FiniteType.of_restrictScalars_finiteType R A₀ A
  haveI : IsNoetherianRing A₀ := Algebra.FiniteType.isNoetherianRing R A₀
  have h1 : QuotientsFreeAway R A₀ A := by
    refine qfa (R := R) (A := A₀) (fun M _ _ _ _ _ => ?_) A
    haveI : Module.Finite A₀ M := inferInstance
    have h2 : QuotientsFreeAway R R A₀ := qfa (R := R) (A := R) (fun M _ mR mA tw fin => finmod2 M mR mA (Module.ext' _ _ fun x m => by
    have h := tw.smul_assoc x (1:R) m
    simp only [smul_eq_mul, mul_one, one_smul] at h
    first
      | exact h
      | exact h.symm) fin) A₀
    simpa using h2 M ⊥ Submodule.fg_bot
  obtain ⟨a, ha, h⟩ := h1 A (Submodule.span A₀ ({1} : Set A)) (Submodule.fg_span_singleton _)
  have hN : (Submodule.span A₀ ({1} : Set A)).restrictScalars R = LinearMap.range φ.toLinearMap := by
    ext x
    rw [Submodule.restrictScalars_mem, Submodule.mem_span_singleton, LinearMap.mem_range]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, by rw [← hc, Algebra.smul_def, mul_one]; rfl⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, by rw [← hc, Algebra.smul_def, mul_one]; rfl⟩
  rw [hN] at h
  refine ⟨a, ha, ?_⟩
  obtain ⟨s, _, h2, h3⟩ := h
  set P := LinearMap.range φ.toLinearMap with hP
  refine ⟨P.mkQ '' s, Set.subset_univ _, ?_, fun m _ => ?_⟩
  · apply LinearIndepOn.image_of_comp
    refine LinearIndependent.map' h2 (⊥ : Submodule R (A ⧸ P)).mkQ ?_
    exact Submodule.ker_mkQ _
  · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective P m
    obtain ⟨n, hn⟩ := h3 y trivial
    obtain ⟨p, hp, q, hq, e⟩ := Submodule.mem_sup.1 hn
    refine ⟨n, ?_⟩
    rw [bot_sup_eq, ← map_smul, ← e, map_add]
    have : P.mkQ p = 0 := (Submodule.Quotient.mk_eq_zero P).mpr hp
    rw [this, zero_add, ← Submodule.map_span]
    exact Submodule.mem_map_of_mem hq

end GF
variable (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]
variable {R} {A₀ : Type*} [CommRing A₀] [Algebra R A₀] [Algebra.FiniteType R A₀]
  {A : Type*} [CommRing A] [Algebra R A] [Algebra.FiniteType R A] (φ : A₀ →ₐ[R] A)
theorem _root_.solution {D : Set (PrimeSpectrum R)} (hD : Dense D)
    (h : ∀ x ∈ D, Function.Surjective (Algebra.TensorProduct.map
      (AlgHom.id x.asIdeal.ResidueField x.asIdeal.ResidueField) φ)) :
    ∃ a : R, a ≠ 0 ∧ ∀ y : A, ∃ (n : ℕ) (x : A₀), φ x = a ^ n • y  := by
  classical
  have hc := GF.coker φ
  obtain ⟨P, hP⟩ : ∃ P : Submodule R A, P = LinearMap.range φ.toLinearMap := ⟨_, rfl⟩
  rw [← hP] at hc
  obtain ⟨a, ha, s, _, hli, hgen⟩ := hc
  -- pick a point of D where a does not vanish
  have hne : (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)).Nonempty := by
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
    change a ∉ (⊥ : Ideal R)
    rwa [Ideal.mem_bot]
  obtain ⟨x, hxa, hxD⟩ := hD.inter_open_nonempty _ (PrimeSpectrum.basicOpen a).isOpen hne
  have hxa' : a ∉ x.asIdeal := hxa
  let κ := x.asIdeal.ResidueField
  obtain ⟨ak, hak⟩ : ∃ ak : κ, ak = algebraMap R κ a := ⟨_, rfl⟩
  have hak0 : ak ≠ 0 := by
    rw [hak, Ne, Ideal.algebraMap_residueField_eq_zero]
    exact hxa'
  have hs : s = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro b hb
    obtain ⟨W, hW⟩ : ∃ W : Submodule R (A ⧸ P), W = Submodule.span R s := ⟨_, rfl⟩
    have hli' : LinearIndependent R ((↑) : s → A ⧸ P) := by
      refine LinearIndependent.of_comp (⊥ : Submodule R (A ⧸ P)).mkQ ?_
      exact hli
    let bs : Module.Basis s R W := (Module.Basis.span hli').map (LinearEquiv.ofEq _ _ (by rw [hW, Subtype.range_coe]))
    have hbs : ∀ i : s, ((bs i : W) : A ⧸ P) = i.1 := fun i => by
      simp [bs, Module.Basis.span_apply]
    let cf : W →ₗ[R] R := bs.coord ⟨b, hb⟩
    have hg : ∀ m : A ⧸ P, ∃ n : ℕ, a ^ n • m ∈ W := fun m => by
      obtain ⟨n, hn⟩ := hgen m trivial
      rw [bot_sup_eq, ← hW] at hn
      exact ⟨n, hn⟩
    choose nn hnn using hg
    let f0 : (A ⧸ P) → κ := fun m => algebraMap R κ (cf ⟨_, hnn m⟩) * (ak ^ nn m)⁻¹
    have indep : ∀ (m : A ⧸ P) (k : ℕ) (hk : a ^ k • m ∈ W), f0 m = algebraMap R κ (cf ⟨_, hk⟩) * (ak ^ k)⁻¹ := by
      intro m k hk
      have e : (a ^ k) • (⟨_, hnn m⟩ : W) = (a ^ nn m) • (⟨_, hk⟩ : W) := by
        apply Subtype.ext
        change a ^ k • (a ^ nn m • m) = a ^ nn m • (a ^ k • m)
        rw [smul_comm]
      have e2 := congrArg (fun w => algebraMap R κ (cf w)) e
      simp only [map_smul, smul_eq_mul, map_mul, map_pow, ← hak] at e2
      simp only [f0]
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (pow_ne_zero _ hak0) (pow_ne_zero _ hak0)]
      linear_combination e2
    let f : (A ⧸ P) →ₗ[R] κ :=
      { toFun := f0
        map_add' := fun m m' => by
          have h1 : a ^ (nn m + nn m') • m ∈ W := by
            rw [add_comm, pow_add, mul_smul]; exact W.smul_mem _ (hnn m)
          have h2 : a ^ (nn m + nn m') • m' ∈ W := by
            rw [pow_add, mul_smul]; exact W.smul_mem _ (hnn m')
          have h3 : a ^ (nn m + nn m') • (m + m') ∈ W := by
            rw [smul_add]; exact add_mem h1 h2
          rw [indep _ _ h3, indep _ _ h1, indep _ _ h2, ← add_mul, ← map_add, ← map_add]
          congr 3
          exact Subtype.ext (smul_add _ _ _)
        map_smul' := fun r m => by
          have h1 : a ^ (nn m) • (r • m) ∈ W := by
            rw [smul_comm]; exact W.smul_mem _ (hnn m)
          rw [indep _ _ h1, RingHom.id_apply, Algebra.smul_def]
          simp only [f0]
          rw [← mul_assoc, ← map_mul]
          congr 2
          have : (⟨_, h1⟩ : W) = r • (⟨_, hnn m⟩ : W) := Subtype.ext (smul_comm _ _ _)
          rw [this, map_smul, smul_eq_mul] }
    have hfb : f b = 1 := by
      have h0 : a ^ 0 • b ∈ W := by
        rw [pow_zero, one_smul, hW]; exact Submodule.subset_span hb
      change f0 b = 1
      rw [indep b 0 h0]
      have : (⟨_, h0⟩ : W) = bs ⟨b, hb⟩ := by
        apply Subtype.ext
        rw [hbs]; exact (by rw [pow_zero, one_smul] : a ^ 0 • b = b)
      rw [this]
      simp [cf]
    obtain ⟨g, hg⟩ : ∃ g : A →ₗ[R] κ, g = f ∘ₗ P.mkQ := ⟨_, rfl⟩
    obtain ⟨G, hG⟩ : ∃ G : κ ⊗[R] A →ₗ[κ] κ, G = LinearMap.liftBaseChange κ g := ⟨_, rfl⟩
    have hGz : ∀ z : κ ⊗[R] A₀, G (Algebra.TensorProduct.map (AlgHom.id κ κ) φ z) = 0 := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul c y =>
        rw [Algebra.TensorProduct.map_tmul, hG, LinearMap.liftBaseChange_tmul]
        have : g (φ y) = 0 := by
          have : P.mkQ (φ y) = 0 := (Submodule.Quotient.mk_eq_zero P).mpr (hP ▸ ⟨y, rfl⟩)
          rw [hg, LinearMap.comp_apply, this, map_zero]
        rw [this, smul_zero]
      | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
    obtain ⟨y, hy⟩ := Submodule.mkQ_surjective P b
    obtain ⟨z, hz⟩ := h x hxD ((1 : κ) ⊗ₜ[R] y)
    have := hGz z
    rw [hz, hG, LinearMap.liftBaseChange_tmul, one_smul, hg, LinearMap.comp_apply, hy, hfb] at this
    exact one_ne_zero this
  refine ⟨a, ha, fun y => ?_⟩
  obtain ⟨n, hn⟩ := hgen (P.mkQ y) trivial
  rw [hs, Submodule.span_empty, bot_sup_eq, Submodule.mem_bot, ← map_smul] at hn
  have : a ^ n • y ∈ P := (Submodule.Quotient.mk_eq_zero P).mp hn
  rw [hP] at this
  obtain ⟨z, hz⟩ := this
  exact ⟨n, z, hz⟩
