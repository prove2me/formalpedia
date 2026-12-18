-- Prove2me | solution 1 for KhuranaMittal2026.corollary_2_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:21:33.582151+00:00
-- url     : https://prove2.me/submissions/2310026e-8916-4006-bbf0-c59c341904c0

import Theorems.hex_7b.hex_cd.Thm_KhuranaMittal2026_lemma_2_1_ufd
import Theorems.hex_ba.hex_96.Thm_KhuranaMittal2026_union_sr1
import Mathlib

open KhuranaMittal2026 MvPolynomial TrivSqZeroExt

noncomputable section
namespace KMConstruction

variable {A B K : Type} [CommRing A] [CommRing B] [Field K]

-- A dual number lift records the embedding and a derivation together.
structure Jet (g : A →+* K) where
  map : A →+* DualNumber K
  base : ∀ a, fst (map a) = g a
  kill : ∀ u, IsUnit u → snd (map u) = 0

structure Step (f : A →+* B) : Prop where
  inj : Function.Injective f
  irr : ∀ p, Irreducible p → Irreducible (f p)
  reduce : ∀ a b r s, a * r + b * s = 1 → ∃ c, IsUnit (f a + f b * c)
  extend : ∀ {L : Type} [Field L] (g : B →+* L), Function.Injective g →
    ∀ d : Jet (g.comp f), ∃ e : Jet g, ∀ a, e.map (f a) = d.map a

structure Row (A : Type) [CommRing A] where
  a : A
  b : A
  nz : b ≠ 0
  unimod : ∃ r s, a * r + b * s = 1

abbrev Poly (A : Type) [CommRing A] := MvPolynomial (Row A) A

def form (i : Row A) : Poly A := C i.a + C i.b * X i

def den (A : Type) [CommRing A] : Submonoid (Poly A) :=
  Submonoid.closure (Set.range form)

lemma primitive (i : Row A) (c : A) (h : C c ∣ form i) : IsUnit c := by
  have ha : c ∣ i.a := by simpa [form] using map_dvd (eval fun _ => (0 : A)) h
  have hab : c ∣ i.a + i.b := by simpa [form] using map_dvd (eval fun _ => (1 : A)) h
  have hb : c ∣ i.b := by simpa using dvd_sub hab ha
  obtain ⟨r, s, hrs⟩ := i.unimod
  exact isUnit_iff_dvd_one.mpr (hrs ▸ dvd_add (dvd_mul_of_dvd_left ha r) (dvd_mul_of_dvd_left hb s))

variable [IsDomain A] [UniqueFactorizationMonoid A]

lemma prime_form (i : Row A) : Prime (form i) := by
  have hlin : (C i.b * X i : Poly A).totalDegree = 1 := by
    rw [totalDegree_mul_of_isDomain (by simp [i.nz]) (by simp), totalDegree_C, totalDegree_X]
  have hdeg : (form i).totalDegree = 1 := by
    unfold form
    rw [totalDegree_add_eq_right_of_totalDegree_lt (by simp [hlin]), hlin]
  have hne : form i ≠ 0 := by intro h; simp [h] at hdeg
  have hc (p : Poly A) (h : p ∣ form i) (hd : p.totalDegree = 0) : IsUnit p := by
    rw [totalDegree_eq_zero_iff_eq_C] at hd
    rw [hd] at h ⊢
    exact (primitive i _ h).map C
  apply UniqueFactorizationMonoid.irreducible_iff_prime.mp
  constructor
  · intro hu
    have := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    omega
  · intro p q he
    rw [he] at hdeg hne
    rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)] at hdeg
    rcases show p.totalDegree = 0 ∨ q.totalDegree = 0 by omega with h | h
    · exact Or.inl (hc p ⟨q, he⟩ h)
    · exact Or.inr (hc q ⟨p, he.trans (mul_comm _ _)⟩ h)

lemma den_ne : den A ≤ nonZeroDivisors (Poly A) := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨i, rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (prime_form i).ne_zero

lemma prime_constant (p : A) (hp : Irreducible p) : Prime (C p : Poly A) := by
  apply UniqueFactorizationMonoid.irreducible_iff_prime.mp
  constructor
  · intro hu
    exact hp.not_isUnit (by simpa using hu.map (eval fun _ => (0 : A)))
  · intro x y h
    obtain ⟨a, _, rfl⟩ := (dvd_C_iff_exists hp.ne_zero).mp (show x ∣ C p from ⟨y, h⟩)
    obtain ⟨b, _, rfl⟩ := (dvd_C_iff_exists hp.ne_zero).mp (show y ∣ C p from ⟨_, h.trans (mul_comm _ _)⟩)
    rw [← map_mul] at h
    exact (hp.isUnit_or_isUnit ((C_injective _ _) h)).imp (fun ha => ha.map C) (fun hb => hb.map C)

lemma constant_not_dvd (p : A) (hp : Irreducible p) (s : Poly A) (hs : s ∈ den A) :
    ¬ C p ∣ s := by
  induction hs using Submonoid.closure_induction_left with
  | one => exact fun h => (prime_constant p hp).not_isUnit (isUnit_iff_dvd_one.mpr h)
  | mul_left x hx y _ ih =>
    obtain ⟨i, rfl⟩ := hx
    intro h
    exact ((prime_constant p hp).dvd_or_dvd h).elim (fun hd => hp.not_isUnit (primitive i p hd)) ih

-- Peel a prime from either factor of a denominator. This handles cancellation in a unit fraction.
lemma kill_divisor (d : Poly A →+* DualNumber K)
    (hu : ∀ u, IsUnit u → snd (d u) = 0) (hf : ∀ i, snd (d (form i)) = 0)
    (s : Poly A) (hs : s ∈ den A) : ∀ x, x ∣ s → snd (d x) = 0 := by
  induction hs using Submonoid.closure_induction_left with
  | one => exact fun x hx => hu x (isUnit_iff_dvd_one.mpr hx)
  | mul_left p hp s _ ih =>
    obtain ⟨i, rfl⟩ := hp
    rintro x ⟨y, he⟩
    have h := prime_form i
    rcases h.dvd_or_dvd (show form i ∣ x * y from ⟨s, he.symm⟩) with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · rw [mul_assoc] at he
      have hz := ih z ⟨y, mul_left_cancel₀ h.ne_zero he⟩
      rw [map_mul, DualNumber.snd_mul, hz, hf, mul_zero, zero_mul, add_zero]
    · rw [mul_left_comm x] at he
      exact ih x ⟨z, mul_left_cancel₀ h.ne_zero he⟩

lemma eval_base {σ : Type} {R : Type} [CommRing R] (g : MvPolynomial σ R →+* K)
    (d : R →+* DualNumber K) (v : σ → DualNumber K)
    (hd : ∀ a, fst (d a) = g (C a)) (hv : ∀ i, fst (v i) = g (X i)) :
    ∀ p, fst (eval₂Hom d v p) = g p := by
  have h : (fstHom K K K).toRingHom.comp (eval₂Hom d v) = g := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change fst (eval₂Hom d v (C a)) = _
      rw [eval₂Hom_C, hd]
    · intro i
      change fst (eval₂Hom d v (X i)) = _
      rw [eval₂Hom_X', hv]
  exact RingHom.congr_fun h

variable [Algebra (Poly A) B] [IsLocalization (den A) B]

lemma extend_jet (g : B →+* K) (hg : Function.Injective g)
    (d : Jet (g.comp ((algebraMap (Poly A) B).comp C))) :
    ∃ e : Jet g, ∀ a, e.map (algebraMap (Poly A) B (C a)) = d.map a := by
  let f := algebraMap (Poly A) B
  let k := g.comp f
  have hk : Function.Injective k := hg.comp (IsLocalization.injective B den_ne)
  let v (i : Row A) : DualNumber K :=
    (k (X i), -(snd (d.map i.a) + snd (d.map i.b) * k (X i)) / k (C i.b))
  let D := eval₂Hom d.map v
  have base : ∀ p, fst (D p) = k p := eval_base k d.map v d.base (fun _ => rfl)
  have units (u : Poly A) (hu : IsUnit u) : snd (D u) = 0 := by
    obtain ⟨r, hr, rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    unfold D
    rw [eval₂Hom_C, d.kill r hr]
  have forms (i : Row A) : snd (D (form i)) = 0 := by
    have hb : k (C i.b) ≠ 0 := (map_ne_zero_iff k hk).mpr (by simp [i.nz])
    have hbase : fst (d.map i.b) = k (C i.b) := d.base i.b
    unfold form D
    rw [map_add, map_mul, eval₂Hom_C, eval₂Hom_C, eval₂Hom_X', snd_add, DualNumber.snd_mul, hbase]
    simp only [v, fst_mk, snd_mk]
    rw [mul_div_cancel₀ _ hb]
    ring
  have inv (s : den A) : IsUnit (D s) := by
    rw [isUnit_iff_isUnit_fst, base]
    exact (IsLocalization.map_units B s).map g
  let E : B →+* DualNumber K := IsLocalization.lift inv
  have Eeq (x : Poly A) : E (f x) = D x := IsLocalization.lift_eq inv x
  have Eb : ∀ x, fst (E x) = g x := by
    have h : (fstHom K K K).toRingHom.comp E = g := by
      apply IsLocalization.ringHom_ext (den A)
      apply RingHom.ext
      intro x
      change fst (E (f x)) = k x
      rw [Eeq, base]
    exact RingHom.congr_fun h
  have Eu (u : B) (hu : IsUnit u) : snd (E u) = 0 := by
    obtain ⟨⟨x, s⟩, he⟩ := IsLocalization.surj (den A) u
    change u * f s = f x at he
    have hx : IsUnit (algebraMap (Poly A) B x) := he ▸ hu.mul (IsLocalization.map_units B s)
    obtain ⟨m, hm, hxm⟩ := (IsLocalization.algebraMap_isUnit_iff (den A)).mp hx
    have hz := kill_divisor D units forms m hm x hxm
    have hs := kill_divisor D units forms s s.property s (dvd_refl _)
    have h := congrArg (fun z => snd (E z)) he
    rw [map_mul, Eeq, Eeq, DualNumber.snd_mul, hs, hz, mul_zero, zero_add, base] at h
    exact (mul_eq_zero.mp h).resolve_right ((IsLocalization.map_units B s).map g).ne_zero
  refine ⟨⟨E, Eb, Eu⟩, fun a => ?_⟩
  change E (f (C a)) = _
  rw [Eeq]
  exact eval₂Hom_C ..

lemma local_step : Step ((algebraMap (Poly A) B).comp C) := by
  let f := algebraMap (Poly A) B
  have inj : Function.Injective f := IsLocalization.injective B den_ne
  refine ⟨inj.comp (C_injective _ _), ?_, ?_, fun g hg d => extend_jet g hg d⟩
  · intro p hp
    have hn : f (C p) ≠ 0 := (map_ne_zero_iff f inj).mpr (by simp [hp.ne_zero])
    have hu : ¬ IsUnit (f (C p)) := by
      intro h
      obtain ⟨s, hs, hps⟩ := (IsLocalization.algebraMap_isUnit_iff (den A) (S := B)).mp h
      exact constant_not_dvd p hp s hs hps
    have := IsLocalization.isDomain_of_le_nonZeroDivisors B (den_ne (A := A))
    exact ((IsLocalization.toLocalizationMap (den A) B).map_prime (prime_constant p hp) hn hu).irreducible
  · intro a b r s hrs
    by_cases h : b = 0
    · subst b
      simp only [zero_mul, add_zero] at hrs
      use 0
      rw [mul_zero, add_zero]
      exact (isUnit_iff_exists_inv.mpr ⟨r, hrs⟩).map _
    · let i : Row A := ⟨a, b, h, r, s, hrs⟩
      have hu := IsLocalization.map_units B
        (⟨form i, Submonoid.subset_closure (Set.mem_range_self i)⟩ : den A)
      change IsUnit (f (C a + C b * X i)) at hu
      rw [map_add, map_mul] at hu
      exact ⟨f (X i), hu⟩

end KMConstruction

namespace KMConstruction

structure Stage where
  R : Type
  [ring : CommRing R]
  [dom : IsDomain R]
  [ufd : UniqueFactorizationMonoid R]

attribute [local instance] Stage.ring Stage.dom Stage.ufd

def grow (S : Stage) : Stage where
  R := Localization (den S.R)
  dom := IsLocalization.isDomain_localization den_ne

def link (S : Stage) : S.R →+* (grow S).R :=
  (algebraMap (Poly S.R) (Localization (den S.R))).comp C

lemma link_step (S : Stage) : Step (link S) :=
  local_step (A := S.R) (B := Localization (den S.R))

section Limit

variable (T : ℕ → Stage) (f : ∀ i, (T i).R →+* (T (i+1)).R)

def trans (i j : ℕ) (h : i ≤ j) : (T i).R →+* (T j).R :=
  Nat.leRec (motive := fun k _ => (T i).R →+* (T k).R) (RingHom.id _)
    (fun {k} _ t => (f k).comp t) h

lemma trans_self (i : ℕ) : trans T f i i le_rfl = RingHom.id _ := by
  unfold trans
  rw [Nat.leRec_self]

lemma trans_succ (i j : ℕ) (h : i ≤ j) :
    trans T f i (j+1) (Nat.le_succ_of_le h) = (f j).comp (trans T f i j h) := by
  unfold trans
  rw [Nat.leRec_succ _ _ h]

instance system : DirectedSystem (fun i => (T i).R) (trans T f · · ·) where
  map_self := by intro i x; rw [trans_self]; rfl
  map_map := by
    intro k j i hij hjk x
    induction hjk with
    | refl => rw [trans_self]; rfl
    | @step k h ih =>
      rw [trans_succ T f j k h, trans_succ T f i k (hij.trans h), RingHom.comp_apply,
        RingHom.comp_apply, ih]

structure Limit {L : Type} [CommRing L] (j : ∀ i, (T i).R →+* L) : Prop where
  inj : ∀ i, Function.Injective (j i)
  compat : ∀ i a, j (i+1) (f i a) = j i a
  cover : ∀ x : L, ∃ i a, j i a = x
  lift : ∀ {W : Type} [CommRing W] (h : ∀ i, (T i).R →+* W),
    (∀ i a, h (i+1) (f i a) = h i a) → ∃ H : L →+* W, ∀ i a, H (j i a) = h i a

lemma make_limit (hs : ∀ i, Step (f i)) :
    ∃ (L : Type) (_ : CommRing L) (_ : IsDomain L) (j : ∀ i, (T i).R →+* L), Limit T f j := by
  let R (i : ℕ) := (T i).R
  let L := DirectLimit R (trans T f)
  let j := DirectLimit.Ring.of R (trans T f)
  have ti (i k : ℕ) (h : i ≤ k) : Function.Injective (trans T f i k h) := by
    induction h with
    | refl => rw [trans_self]; exact Function.injective_id
    | @step k h ih => rw [trans_succ T f i k h]; exact (hs k).inj.comp ih
  have ji (i : ℕ) : Function.Injective (j i) := DirectLimit.mk_injective (trans T f) ti i
  have nd : NoZeroDivisors L := by
    constructor
    intro x y
    obtain ⟨i, a, b, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ (trans T f) x y
    change j i a * j i b = 0 → j i a = 0 ∨ j i b = 0
    rw [← map_mul, ← map_zero (j i), (ji i).eq_iff, (ji i).eq_iff, (ji i).eq_iff, mul_eq_zero]
    exact id
  refine ⟨L, inferInstance, NoZeroDivisors.to_isDomain L, j, ji, ?_, ?_, ?_⟩
  · intro i a
    have h := DirectLimit.Ring.of_f (G := R) (f := trans T f) (Nat.le_succ i) a
    rw [trans_succ T f i i le_rfl, trans_self] at h
    exact h
  · intro x
    obtain ⟨i, a, ha⟩ := DirectLimit.exists_eq_mk (trans T f) x
    exact ⟨i, a, ha.symm⟩
  · intro W _ h hcomp
    have hh (i k : ℕ) (hik : i ≤ k) (a : (T i).R) : h k (trans T f i k hik a) = h i a := by
      induction hik with
      | refl => rw [trans_self]; rfl
      | @step k hk ih => rw [trans_succ T f i k hk, RingHom.comp_apply, hcomp, ih]
    exact ⟨DirectLimit.Ring.lift R (trans T f) W h hh, fun _ _ => rfl⟩

variable {T f} {L : Type} [CommRing L] [IsDomain L] {j : ∀ i, (T i).R →+* L}

omit [IsDomain L] in
lemma Limit.mono (h : Limit T f j) : Monotone fun i => (j i).range := by
  intro i k hik
  induction hik with
  | refl => exact le_rfl
  | @step k _ ih =>
    apply ih.trans
    rintro _ ⟨a, rfl⟩
    exact ⟨f k a, h.compat k a⟩

lemma Limit.properties (h : Limit T f j) (hs : ∀ i, Step (f i)) :
    UniqueFactorizationMonoid L ∧ StableRangeOne L := by
  let R (i : ℕ) := (j i).range
  let e (i : ℕ) : (T i).R ≃+* R i := RingEquiv.ofBijective (j i).rangeRestrict
    ⟨fun _ _ hxy => h.inj i (congrArg Subtype.val hxy), (j i).rangeRestrict_surjective⟩
  have hr (i : ℕ) : UniqueFactorizationMonoid (R i) :=
    (e i).toMulEquiv.uniqueFactorizationMonoid (T i).ufd
  have hu : UniqueFactorizationMonoid ↥(⨆ i, R i) := by
    apply lemma_2_1_ufd R h.mono hr
    intro i p hp
    obtain ⟨a, rfl⟩ := (e i).surjective p
    have he : Subring.inclusion (h.mono (Nat.le_succ i)) (e i a) = e (i+1) (f i a) :=
      Subtype.ext (h.compat i a).symm
    rw [he, MulEquiv.irreducible_iff]
    exact (hs i).irr a ((MulEquiv.irreducible_iff (e i)).mp hp)
  have hs1 : StableRangeOne ↥(⨆ i, R i) := by
    apply union_sr1 R h.mono
    rintro i _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ ⟨_, ⟨r, rfl⟩, _, ⟨s, rfl⟩, he⟩
    have he' : a * r + b * s = 1 := h.inj i (by simpa only [map_add, map_mul, map_one] using he)
    obtain ⟨c, hc⟩ := (hs i).reduce a b r s he'
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hc
    refine ⟨j (i+1) c, ⟨c, rfl⟩, j (i+1) v, ⟨v, rfl⟩, ?_⟩
    simpa only [map_add, map_mul, map_one, h.compat] using congrArg (j (i+1)) hv
  let U := ⨆ i, R i
  have surj : Function.Surjective U.subtype := by
    intro x
    obtain ⟨i, a, rfl⟩ := h.cover x
    exact ⟨⟨j i a, le_iSup R i (show j i a ∈ R i from ⟨a, rfl⟩)⟩, rfl⟩
  let E := RingEquiv.ofBijective U.subtype ⟨Subtype.val_injective, surj⟩
  refine ⟨E.toMulEquiv.uniqueFactorizationMonoid hu, ?_⟩
  rintro a b ⟨r, s, he⟩
  obtain ⟨c, hc⟩ := hs1 (E.symm a) (E.symm b) ⟨E.symm r, E.symm s, by
    rw [← map_mul, ← map_mul, ← map_add, he, map_one]⟩
  exact ⟨E c, by simpa only [map_add, map_mul, RingEquiv.apply_symm_apply] using hc.map E⟩

variable {K : Type} [Field K]

omit [IsDomain L] in
lemma Limit.extend (h : Limit T f j) (hs : ∀ i, Step (f i)) (g : L →+* K)
    (hg : Function.Injective g) (d : Jet (g.comp (j 0))) :
    ∃ D : Jet g, ∀ a, D.map (j 0 a) = d.map a := by
  let J (i : ℕ) := Jet (g.comp (j i))
  have next (i : ℕ) (u : J i) : ∃ v : J (i+1), ∀ a, v.map (f i a) = u.map a := by
    let u' : Jet ((g.comp (j (i+1))).comp (f i)) :=
      ⟨u.map, fun a => by simp only [u.base, RingHom.comp_apply, h.compat], u.kill⟩
    exact (hs i).extend _ (hg.comp (h.inj (i+1))) u'
  choose step hstep using next
  let D : ∀ i, J i := Nat.rec (motive := J) d step
  obtain ⟨H, hH⟩ := h.lift (fun i => (D i).map) (fun i => hstep i (D i))
  have base (x : L) : fst (H x) = g x := by
    obtain ⟨i, a, rfl⟩ := h.cover x
    rw [hH]
    exact (D i).base a
  have kill (u : L) (hu : IsUnit u) : snd (H u) = 0 := by
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
    obtain ⟨i, a, ha⟩ := h.cover u
    obtain ⟨k, b, hb⟩ := h.cover v
    let m := max i k
    obtain ⟨x, hx⟩ := h.mono (le_max_left i k) (show u ∈ (j i).range from ⟨a, ha⟩)
    obtain ⟨y, hy⟩ := h.mono (le_max_right i k) (show v ∈ (j k).range from ⟨b, hb⟩)
    have hxy : x * y = 1 := h.inj m (by rw [map_mul, map_one, hx, hy, hv])
    rw [← hx, hH]
    exact (D m).kill x (isUnit_iff_exists_inv.mpr ⟨y, hxy⟩)
  exact ⟨⟨H, base, kill⟩, hH 0⟩

end Limit

lemma envelope (S : Stage) :
    ∃ (L : Type) (_ : CommRing L) (_ : IsDomain L) (_ : UniqueFactorizationMonoid L)
      (φ : S.R →+* L), Function.Injective φ ∧ StableRangeOne L ∧
        ∀ {K : Type} [Field K] (g : L →+* K), Function.Injective g →
          ∀ d : Jet (g.comp φ), ∃ D : Jet g, ∀ a, D.map (φ a) = d.map a := by
  let T : ℕ → Stage := Nat.rec (motive := fun _ => Stage) S (fun _ A => grow A)
  let f : ∀ i, (T i).R →+* (T (i+1)).R := fun i => link (T i)
  have hs (i : ℕ) : Step (f i) := link_step (T i)
  obtain ⟨L, r, dom, j, h⟩ := make_limit T f hs
  obtain ⟨hu, hs1⟩ := h.properties hs
  exact ⟨L, r, dom, hu, j 0, h.inj 0, hs1, fun g hg => h.extend hs g hg⟩

variable {F K : Type} [Field F] [Field K]

lemma initial (g : MvPolynomial (Fin 2) F →+* K) (w : Fin 2 → K) :
    ∃ d : Jet g, ∀ i, snd (d.map (X i)) = w i := by
  let d := (inlHom K K).comp (g.comp C)
  let v (i : Fin 2) : DualNumber K := (g (X i), w i)
  have h := eval_base g d v (fun _ => rfl) (fun _ => rfl)
  refine ⟨⟨eval₂Hom d v, h, ?_⟩, ?_⟩
  · intro u hu
    obtain ⟨r, _, rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    rw [eval₂Hom_C]
    rfl
  · intro i
    change snd (eval₂Hom d v (X i)) = _
    rw [eval₂Hom_X']
    rfl

def Jet.der {L : Type} [CommRing L] [Algebra L K] (D : Jet (algebraMap L K)) : Derivation ℤ L K :=
  Derivation.mk' (((sndHom K K).toAddMonoidHom.comp D.map.toAddMonoidHom).toIntLinearMap) (by
    intro a b
    change snd (D.map (a * b)) = a • snd (D.map b) + b • snd (D.map a)
    rw [map_mul, DualNumber.snd_mul, D.base, D.base, Algebra.smul_def, Algebra.smul_def,
      mul_comm (snd (D.map a))])

lemma derivatives {L : Type} [CommRing L] [Algebra L K] (φ : MvPolynomial (Fin 2) F →+* L)
    (he : ∀ d : Jet ((algebraMap L K).comp φ), ∃ D : Jet (algebraMap L K),
      ∀ a, D.map (φ a) = d.map a) (w : Fin 2 → K) :
    ∃ δ : Derivation ℤ L K, (∀ u, IsUnit u → δ u = 0) ∧ ∀ i, δ (φ (X i)) = w i := by
  obtain ⟨d, hd⟩ := initial ((algebraMap L K).comp φ) w
  obtain ⟨D, hD⟩ := he d
  refine ⟨D.der, D.kill, fun i => ?_⟩
  change snd (D.map (φ (X i))) = _
  rw [hD, hd]

end KMConstruction

open KMConstruction

theorem solution (F : Type) [Field F] :
    ∃ (A K : Type) (_ : CommRing A) (_ : IsDomain A) (_ : UniqueFactorizationMonoid A)
      (_ : Field K) (_ : Algebra A K) (_ : IsFractionRing A K) (φ : MvPolynomial (Fin 2) F →+* A)
      (δ₁ δ₂ : Derivation ℤ A K),
      Function.Injective φ ∧ StableRangeOne A ∧ (∀ u : A, IsUnit u → δ₁ u = 0 ∧ δ₂ u = 0) ∧
      δ₁ (φ (MvPolynomial.X 0)) = 1 ∧ δ₂ (φ (MvPolynomial.X 0)) = 0 ∧
      δ₁ (φ (MvPolynomial.X 1)) = 0 ∧ δ₂ (φ (MvPolynomial.X 1)) = 1 := by
  obtain ⟨A, r, dom, ufd, φ, hinj, hsr, he⟩ := envelope { R := MvPolynomial (Fin 2) F }
  let K := FractionRing A
  have h := he (algebraMap A K) (IsFractionRing.injective A K)
  obtain ⟨δ₁, hu₁, h₁⟩ := derivatives φ h ![1, 0]
  obtain ⟨δ₂, hu₂, h₂⟩ := derivatives φ h ![0, 1]
  exact ⟨A, K, r, dom, ufd, inferInstance, inferInstance, inferInstance, φ, δ₁, δ₂, hinj, hsr,
    fun u hu => ⟨hu₁ u hu, hu₂ u hu⟩, h₁ 0, h₂ 0, h₁ 1, h₂ 1⟩
