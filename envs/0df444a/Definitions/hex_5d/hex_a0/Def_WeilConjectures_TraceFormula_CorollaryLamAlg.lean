-- Prove2me | Definitions.hex_5d.hex_a0.Def_WeilConjectures_TraceFormula_CorollaryLamAlg
-- name    : WeilConjectures_TraceFormula_CorollaryLamAlg
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:47:18.666409+00:00
-- url     : https://prove2.me/theorems/5da00d36-5af7-5228-b468-5bd4584e6805
-- title:
--   Flatness over Z/ℓ^m, lifting cocycles through reductions, and truncation of complexes of modules
-- statement:
--   Complexes are those of `ModuleComplexes` (`Cx R`: cochain complexes of $R$-modules indexed by $\mathbb N$).
--   - Over $\mathbb Z/\ell^m$ ($\ell$ prime): every ideal is $(\ell^j)$, $j\le m$; `PowExact ℓ m M` means that $\ell^jx=0$ implies $x\in\ell^{m-j}M$ for all $j\le m$, and such a module is flat (`flat_of_powExact`); the property holds for the zero module and is invariant under isomorphism. The inclusion $(g)\otimes M\to R\otimes M$ is injective under an annihilator condition.
--   - `VanishMod K N c`: every $w\in K^{N+1}$ with $dw\in cK^{N+2}$ is $dt+cs$. Lemmas `lemmaP` and `lemmaS`: under annihilator conditions for $a,b$ with $ab=0$, cocycles modulo $b$ (resp. cocycles of a reduction $K\to K'$ killing $b$) lift to cocycles; `vanishMod_of_red` gives `VanishMod` from the vanishing of cohomology of a reduction.
--   - Truncation: `truncSub L N i` is everything below $N$, the cocycles in degree $N$, and $0$ above; `trunc L N` is the resulting subcomplex with inclusion `truncι` (a quasi-isomorphism when $L$ has no cohomology above $N$), functorial (`truncMap`) and compatible with homotopies. `gen g` is the generator of $(g)$.
-- source:
--   Auxiliary material of this formalization (homological algebra (flat truncation)), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Flatness over Z/ℓ^m, lifting cocycles through reductions, and truncation of complexes of modules -/

noncomputable section

namespace WeilConjectures.TraceFormula.Lam

open WeilConjectures.TraceFormula.Model TensorProduct

universe u u' v v'

section Flat

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- The generator `g` of the ideal `(g)`, as an element of it. -/
abbrev gen (g : R) : Ideal.span ({g} : Set R) := ⟨g, Ideal.mem_span_singleton_self g⟩

lemma exists_eq_gen_tmul (g : R) (t : Ideal.span ({g} : Set R) ⊗[R] M) :
    ∃ x : M, t = gen g ⊗ₜ x := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [TensorProduct.tmul_zero]⟩
  | tmul i x =>
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp i.2
    refine ⟨r • x, ?_⟩
    rw [← TensorProduct.smul_tmul]
    congr 1
    exact Subtype.ext (by simp [← hr])
  | add s t hs ht =>
    obtain ⟨x, rfl⟩ := hs
    obtain ⟨y, rfl⟩ := ht
    exact ⟨x + y, (TensorProduct.tmul_add _ _ _).symm⟩

lemma rTensor_injective_span (g : R)
    (h : ∀ x : M, g • x = 0 → ∃ (c : R) (y : M), c * g = 0 ∧ x = c • y) :
    Function.Injective ((Ideal.span ({g} : Set R)).subtype.rTensor M) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨x, rfl⟩ := exists_eq_gen_tmul g t
  have hx : g • x = 0 := by
    have := congrArg (TensorProduct.lid R M) ht
    rwa [LinearMap.rTensor_tmul, Submodule.subtype_apply, TensorProduct.lid_tmul, map_zero]
      at this
  obtain ⟨c, y, hc, rfl⟩ := h x hx
  rw [← TensorProduct.smul_tmul]
  have : c • gen g = 0 := Subtype.ext (by simp [hc])
  rw [this, TensorProduct.zero_tmul]

variable (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (m : ℕ)

omit hℓ in
lemma natCast_pow_self : ((ℓ : ZMod (ℓ ^ m)) ^ m) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

lemma ideal_eq_span_pow (I : Ideal (ZMod (ℓ ^ m))) :
    ∃ j ≤ m, I = Ideal.span {((ℓ : ZMod (ℓ ^ m)) ^ j)} := by
  let π : ℤ →+* ZMod (ℓ ^ m) := Int.castRingHom _
  have hπ : Function.Surjective π := ZMod.intCast_surjective
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (I.comap π)).principal
  have hm : ((ℓ ^ m : ℕ) : ℤ) ∈ I.comap π := by
    rw [Ideal.mem_comap]
    convert I.zero_mem
    rw [map_natCast, ZMod.natCast_self]
  rw [hd, Submodule.mem_span_singleton] at hm
  obtain ⟨a, ha⟩ := hm
  have hdvd : d.natAbs ∣ ℓ ^ m := by
    refine ⟨a.natAbs, ?_⟩
    have := congrArg Int.natAbs ha
    simpa [Int.natAbs_mul, mul_comm] using this.symm
  obtain ⟨j, hj, hdj⟩ := (Nat.dvd_prime_pow hℓ.out).mp hdvd
  refine ⟨j, hj, ?_⟩
  rw [← Ideal.map_comap_of_surjective π hπ I]
  have hd' : Ideal.comap π I = Ideal.span {d} := hd
  rw [hd', Ideal.map_span, Set.image_singleton]
  rcases Int.natAbs_eq d with h | h
  · rw [h, hdj]
    simp [π]
  · rw [h, hdj, map_neg, ← Ideal.span_singleton_neg]
    simp [π]

/-- `ℓ^j x = 0 → x ∈ ℓ^(m-j) M` for all `j ≤ m`: the condition for flatness over `ℤ/ℓ^m`. -/
def PowExact (M : Type v) [AddCommGroup M] [Module (ZMod (ℓ ^ m)) M] : Prop :=
  ∀ j ≤ m, ∀ x : M, ((ℓ : ZMod (ℓ ^ m)) ^ j) • x = 0 →
    ∃ y : M, x = ((ℓ : ZMod (ℓ ^ m)) ^ (m - j)) • y

theorem flat_of_powExact {M : Type v} [AddCommGroup M] [Module (ZMod (ℓ ^ m)) M]
    (h : PowExact ℓ m M) : Module.Flat (ZMod (ℓ ^ m)) M := by
  rw [Module.Flat.iff_rTensor_injective']
  intro I
  obtain ⟨j, hj, rfl⟩ := ideal_eq_span_pow ℓ m I
  refine rTensor_injective_span _ fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := h j hj x hx
  refine ⟨_, y, ?_, rfl⟩
  rw [← pow_add, Nat.sub_add_cancel hj, natCast_pow_self]

omit hℓ in
lemma powExact_of_subsingleton {M : Type v} [AddCommGroup M] [Module (ZMod (ℓ ^ m)) M]
    [Subsingleton M] : PowExact ℓ m M :=
  fun _ _ _ _ ↦ ⟨0, Subsingleton.elim _ _⟩

omit hℓ in
lemma powExact_of_linearEquiv {M : Type v} [AddCommGroup M] [Module (ZMod (ℓ ^ m)) M]
    {M' : Type v'} [AddCommGroup M'] [Module (ZMod (ℓ ^ m)) M'] (e : M ≃ₗ[ZMod (ℓ ^ m)] M')
    (h : PowExact ℓ m M) : PowExact ℓ m M' := fun j hj x hx ↦ by
  obtain ⟨y, hy⟩ := h j hj (e.symm x) (by rw [← map_smul, hx, map_zero])
  exact ⟨e y, by rw [← map_smul, ← hy, LinearEquiv.apply_symm_apply]⟩

end Flat

section Lift

variable {R : Type u} [CommRing R] (K : Cx.{u, v} R)

/-- Every `w` with `d w ∈ c K` is of the form `d t + c s`. -/
def VanishMod (N : ℕ) (c : R) : Prop :=
  ∀ w : K.X (N + 1), (∃ u, K.d (N + 1) w = c • u) → ∃ t s, w = K.d N t + c • s

variable {K}

lemma lemmaP {N : ℕ} {a b : R} (hab : a * b = 0)
    (h1 : ∀ v : K.X (N + 1), b • v = 0 → ∃ w, v = a • w)
    (h2 : ∀ u : K.X (N + 1 + 1), a • u = 0 → ∃ u', u = b • u')
    (h3 : VanishMod K N b) {y : K.X N} (hy : K.d N (b • y) = 0) :
    ∃ y', K.d N y' = 0 ∧ b • y' = b • y := by
  rw [map_smul] at hy
  obtain ⟨w, hw⟩ := h1 _ hy
  have hdw : a • K.d (N + 1) w = 0 := by rw [← map_smul, ← hw, K.d_d_apply]
  obtain ⟨u', hu'⟩ := h2 _ hdw
  obtain ⟨t, s, rfl⟩ := h3 w ⟨u', hu'⟩
  refine ⟨y - a • t, ?_, ?_⟩
  · rw [map_sub, hw, map_smul, smul_add, smul_smul, hab, zero_smul, add_zero, sub_self]
  · rw [smul_sub, smul_smul, mul_comm, hab, zero_smul, sub_zero]

variable {S : Type u'} [CommRing S] {σ : R →+* S} {K' : Cx.{u', v'} S}
  {π : ∀ i, K.X i →ₛₗ[σ] K'.X i}

lemma lemmaS (hπ : Cx.IsChain K K' π) {N : ℕ} {a b : R} (hab : b * a = 0) (hb : σ b = 0)
    (hs : Function.Surjective (π N)) (hk : ∀ v : K.X (N + 1), π (N + 1) v = 0 → ∃ w, v = b • w)
    (h2 : ∀ u : K.X (N + 1 + 1), b • u = 0 → ∃ u', u = a • u') (h3 : VanishMod K N a)
    {z : K'.X N} (hz : K'.d N z = 0) : ∃ y, K.d N y = 0 ∧ π N y = z := by
  obtain ⟨y₀, rfl⟩ := hs z
  obtain ⟨w, hw⟩ := hk _ (by rw [hπ N y₀, hz])
  have hdw : b • K.d (N + 1) w = 0 := by rw [← map_smul, ← hw, K.d_d_apply]
  obtain ⟨u', hu'⟩ := h2 _ hdw
  obtain ⟨t, s, rfl⟩ := h3 w ⟨u', hu'⟩
  refine ⟨y₀ - b • t, ?_, ?_⟩
  · rw [map_sub, hw, map_smul, smul_add, smul_smul, hab, zero_smul, add_zero, sub_self]
  · rw [map_sub, map_smulₛₗ, hb, zero_smul, sub_zero]

lemma vanishMod_of_red (hπ : Cx.IsChain K K' π) {N : ℕ} {c : R} (hc : σ c = 0)
    (hs : Function.Surjective (π N)) (hk : ∀ v : K.X (N + 1), π (N + 1) v = 0 → ∃ w, v = c • w)
    (hvan : ∀ w' : K'.X (N + 1), K'.d (N + 1) w' = 0 → ∃ t', w' = K'.d N t') :
    VanishMod K N c := by
  rintro w ⟨u, hu⟩
  obtain ⟨t', ht'⟩ := hvan (π (N + 1) w) (by rw [← hπ, hu, map_smulₛₗ, hc, zero_smul])
  obtain ⟨t, rfl⟩ := hs t'
  obtain ⟨s, hs'⟩ := hk (w - K.d N t) (by rw [map_sub, ht', hπ, sub_self])
  exact ⟨t, s, by rw [← hs', add_sub_cancel]⟩

end Lift

section Trunc

variable {R : Type u} [CommRing R] (L : Cx.{u, v} R) (N : ℕ)

/-- The truncation submodules: everything below `N`, cocycles in degree `N`, zero above. -/
def truncSub (i : ℕ) : Submodule R (L.X i) :=
  if i < N then ⊤ else if i = N then L.cyc i else ⊥

variable {L N}

lemma truncSub_of_lt {i : ℕ} (hi : i < N) : truncSub L N i = ⊤ := if_pos hi

lemma truncSub_self : truncSub L N N = L.cyc N := by
  rw [truncSub, if_neg (lt_irrefl N), if_pos rfl]

lemma truncSub_of_gt {i : ℕ} (hi : N < i) : truncSub L N i = ⊥ := by
  rw [truncSub, if_neg (by omega), if_neg (by omega)]

lemma eq_zero_of_mem_truncSub {i : ℕ} (hi : N < i) {x : L.X i} (hx : x ∈ truncSub L N i) :
    x = 0 := by
  rwa [truncSub_of_gt hi, Submodule.mem_bot] at hx

lemma d_eq_zero_of_mem_truncSub {i : ℕ} (hi : N ≤ i) {x : L.X i} (hx : x ∈ truncSub L N i) :
    L.d i x = 0 := by
  rcases hi.lt_or_eq with hi | rfl
  · rw [eq_zero_of_mem_truncSub hi hx, map_zero]
  · rw [truncSub_self] at hx
    exact hx

lemma d_mem_truncSub {i : ℕ} {x : L.X i} (hx : x ∈ truncSub L N i) :
    L.d i x ∈ truncSub L N (i + 1) := by
  rcases lt_trichotomy (i + 1) N with h | h | h
  · rw [truncSub_of_lt h]
    exact Submodule.mem_top
  · subst h
    rw [truncSub_self]
    exact L.d_d_apply i x
  · rw [d_eq_zero_of_mem_truncSub (by omega) hx]
    exact zero_mem _

variable (L N)

/-- The truncation of a complex at `N`. -/
def trunc : Cx.{u, v} R where
  X i := truncSub L N i
  d i := (L.d i).restrict fun _ hx ↦ d_mem_truncSub hx
  d_d i := by
    ext x
    exact L.d_d_apply i x

/-- The inclusion of the truncation into the complex. -/
def truncι (i : ℕ) : (trunc L N).X i →ₗ[R] L.X i := (truncSub L N i).subtype

lemma isChain_truncι : Cx.IsChain (trunc L N) L (truncι L N) := fun _ _ ↦ rfl

lemma truncι_injective (i : ℕ) : Function.Injective (truncι L N i) := Subtype.val_injective

variable {L N}

lemma subsingleton_trunc {i : ℕ} (hi : N < i) : Subsingleton ((trunc L N).X i) := by
  change Subsingleton (truncSub L N i)
  rw [truncSub_of_gt hi]
  infer_instance

theorem isQIso_truncι
    (hvan : ∀ i, N < i + 1 → ∀ y : L.X (i + 1), L.d (i + 1) y = 0 → y ∈ LinearMap.range (L.d i)) :
    Cx.IsQIso (trunc L N) L (truncι L N) where
  inj0 x _ hx := truncι_injective L N 0 (by rw [hx, map_zero])
  surj0 y hy := by
    have hmem : y ∈ truncSub L N 0 := by
      rcases Nat.eq_zero_or_pos N with hN | hN
      · subst hN
        rw [truncSub_self]
        exact hy
      · rw [truncSub_of_lt hN]
        exact Submodule.mem_top
    exact ⟨(⟨y, hmem⟩ : truncSub L N 0), Subtype.ext hy, rfl⟩
  inj i x _ hx := by
    obtain ⟨y, hy⟩ := hx
    by_cases hi : i < N
    · refine ⟨⟨y, by rw [truncSub_of_lt hi]; exact Submodule.mem_top⟩, Subtype.ext ?_⟩
      exact hy
    · have : x = 0 := Subtype.ext (eq_zero_of_mem_truncSub (by omega) x.2)
      rw [this]
      exact zero_mem _
  surj i y hy := by
    by_cases hi : i + 1 ≤ N
    · have hmem : y ∈ truncSub L N (i + 1) := by
        rcases hi.lt_or_eq with hi | hi
        · rw [truncSub_of_lt hi]
          exact Submodule.mem_top
        · subst hi
          rw [truncSub_self]
          exact hy
      refine ⟨(⟨y, hmem⟩ : truncSub L N (i + 1)), Subtype.ext hy, ?_⟩
      change y - y ∈ _
      rw [sub_self]
      exact zero_mem _
    · refine ⟨0, map_zero _, ?_⟩
      rw [map_zero, zero_sub]
      exact neg_mem (hvan i (by omega) y hy)

variable {S : Type u'} [CommRing S] {σ : R →+* S} {L' : Cx.{u', v'} S}
  {f : ∀ i, L.X i →ₛₗ[σ] L'.X i}

lemma map_mem_truncSub (hf : Cx.IsChain L L' f) {i : ℕ} {x : L.X i} (hx : x ∈ truncSub L N i) :
    f i x ∈ truncSub L' N i := by
  rcases lt_trichotomy i N with h | h | h
  · rw [truncSub_of_lt h]
    exact Submodule.mem_top
  · subst h
    rw [truncSub_self] at hx ⊢
    exact Cx.mem_cyc_of_chain hf hx
  · rw [eq_zero_of_mem_truncSub h hx, map_zero]
    exact zero_mem _

/-- The map induced on truncations by a chain map. -/
def truncMap (hf : Cx.IsChain L L' f) (i : ℕ) : (trunc L N).X i →ₛₗ[σ] (trunc L' N).X i :=
  (f i).restrict fun _ hx ↦ map_mem_truncSub hf hx

lemma isChain_truncMap (hf : Cx.IsChain L L' f) :
    Cx.IsChain (trunc L N) (trunc L' N) (truncMap hf) := fun i x ↦
  Subtype.ext (hf i (truncι L N i x))

lemma truncι_truncMap (hf : Cx.IsChain L L' f) (i : ℕ) (x : (trunc L N).X i) :
    truncι L' N i (truncMap hf i x) = f i (truncι L N i x) := rfl

lemma htp_trunc {g : ∀ i, L.X i →ₛₗ[σ] L'.X i} (hf : Cx.IsChain L L' f)
    (hg : Cx.IsChain L L' g) (h : Cx.Htp L L' f g) :
    Cx.Htp (trunc L N) (trunc L' N) (truncMap (N := N) hf) (truncMap hg) := by
  obtain ⟨s, hs⟩ := h
  have hmem : ∀ i (x : L.X (i + 1)), x ∈ truncSub L N (i + 1) → s i x ∈ truncSub L' N i :=
    fun i x hx ↦ by
      by_cases hi : i < N
      · rw [truncSub_of_lt hi]
        exact Submodule.mem_top
      · rw [eq_zero_of_mem_truncSub (by omega) hx, map_zero]
        exact zero_mem _
  refine ⟨fun i ↦ (s i).restrict (hmem i), fun i x ↦ Subtype.ext ?_⟩
  change g i (truncι L N i x) = f i (truncι L N i x) + _
  rw [hs i (truncι L N i x)]
  congr 1
  cases i with
  | zero => rfl
  | succ i => rfl

end Trunc

end WeilConjectures.TraceFormula.Lam


