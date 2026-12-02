-- Prove2me | Definitions.hex_14.hex_4d.Def_HodgeComputerFormal_CechDeRham_PermRegular_PoleFilt
-- name    : HodgeComputerFormal_CechDeRham_PermRegular_PoleFilt
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:03:18.24894+00:00
-- url     : https://prove2.me/theorems/144d9c94-3c2a-5570-8bbe-197a5d60495c
-- title:
--   HodgeComputer definitions: CechDeRham PermRegular PoleFilt
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_PermRegular_PoleFilt` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/PermRegular.lean

import Definitions.hex_43.hex_14.Def_HodgeComputerFormal_CechDeRham_PermRegular_Core
import Theorems.hex_c7.hex_2d.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cechDeRham_permRegular_basics

set_option autoImplicit false

noncomputable section

open scoped TensorProduct BigOperators

namespace HodgeComputer.CechDeRham

universe u

section PermRegularPoleFilt

variable {A : Type u} [CommRing A]

private theorem mkMod_eq_zero_iff_pf {c : ℕ} {t : Fin c → A}
    (hreg : IsPermRegular A t) (a : A) (α : Fin c → ℕ) :
    mkMod t a α = 0 ↔ a ∈ powIdeal t Finset.univ (fun i => α i + 1) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_permRegular_basics.mkMod_eq_zero_iff hreg a α

def multiDeg {c : ℕ} (α : Fin c → ℕ) : ℕ :=
  ∑ i : Fin c, α i

/-- Monomial `t ^ α = ∏ i, t i ^ α i`. -/
def tPow {c : ℕ} (t : Fin c → A) (α : Fin c → ℕ) : A :=
  ∏ i : Fin c, t i ^ α i

/-- Increasing pole filtration `poleFilt A t N ≤ localCohomMod A t` (`⊥` for `N < 0`). -/
def poleFilt (A : Type u) [CommRing A] {c : ℕ} (t : Fin c → A) :
    ℤ → Submodule A (localCohomMod A t)
  | Int.negSucc _ => ⊥
  | Int.ofNat N =>
      Submodule.span A { x | ∃ (a : A) (α : Fin c → ℕ), multiDeg α ≤ N ∧ x = mkMod t a α }

lemma mkMod_mem_poleFilt {c : ℕ} (t : Fin c → A) (a : A) (α : Fin c → ℕ) {N : ℕ}
    (hN : multiDeg α ≤ N) : mkMod t a α ∈ poleFilt A t (Int.ofNat N) :=
  Submodule.subset_span ⟨a, α, hN, rfl⟩

lemma poleFilt_mono {c : ℕ} (t : Fin c → A) {m n : ℤ} (h : m ≤ n) :
    poleFilt A t m ≤ poleFilt A t n := by
  cases m with
  | negSucc _ => exact bot_le
  | ofNat m =>
    cases n with
    | negSucc k =>
      have h' : (m : ℤ) ≤ -((k : ℤ) + 1) := h
      omega
    | ofNat n =>
      have hmn : m ≤ n := Int.ofNat_le.mp h
      refine Submodule.span_mono ?_
      rintro x ⟨a, α, hα, rfl⟩
      exact ⟨a, α, le_trans hα hmn, rfl⟩

lemma poleFilt_exhaustive {c : ℕ} (t : Fin c → A) (z : localCohomMod A t) :
    ∃ N : ℕ, z ∈ poleFilt A t (Int.ofNat N) := by
  induction z using Submodule.Quotient.induction_on with | H z =>
  obtain ⟨m, a, rfl⟩ := exists_mkFrac_eq t z
  exact ⟨c * m, mkMod_mem_poleFilt t a (fun _ => m) (by simp [multiDeg])⟩

lemma tPow_smul_mkMod_self {c : ℕ} (t : Fin c → A) (a : A) (α : Fin c → ℕ) :
    tPow t α • mkMod t a α = mkMod t a 0 := by
  rw [mkMod_smul]
  unfold mkMod mkFrac tPow
  congr 1
  rw [map_mul, map_prod, mul_assoc, mul_comm (∏ i : Fin c, algebraMap A (LocFull A t) (t i ^ α i)),
      mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, pow_succ, mul_assoc, mul_comm (invT t i), ← mul_assoc, ← mul_pow,
      invT_mul_algebraMap, one_pow, one_mul, Pi.zero_apply, zero_add, pow_one]

lemma tPow_smul_mkMod_zero_of_lt {c : ℕ} (t : Fin c → A) (a : A) (α β : Fin c → ℕ)
    {i : Fin c} (hi : α i < β i) :
    tPow t β • mkMod t a α = 0 := by
  rw [mkMod_smul]
  unfold mkMod
  rw [Submodule.Quotient.mk_eq_zero]
  have hdvd : t i ^ (α i + 1) ∣ tPow t β := by
    refine dvd_trans (pow_dvd_pow (t i) (by omega : α i + 1 ≤ β i)) ?_
    exact Finset.dvd_prod_of_mem (fun j => t j ^ β j) (Finset.mem_univ i)
  obtain ⟨q, hq⟩ := hdvd
  have heq : tPow t β * a = (q * a) * t i ^ (α i + 1) := by rw [hq]; ring
  rw [heq]
  exact le_iSup
    (fun j : Fin c => LinearMap.range (locSubMap t (Finset.subset_univ (Finset.univ.erase j))).toLinearMap)
    i (mkFrac_mem_range_erase t (q * a) α i)

lemma tPow_smul_mkMod_zero_of_ne {c : ℕ} (t : Fin c → A) (a : A) {α β : Fin c → ℕ}
    (hle : multiDeg α ≤ multiDeg β) (hne : α ≠ β) :
    tPow t β • mkMod t a α = 0 := by
  have hex : ∃ i : Fin c, α i < β i := by
    by_contra h
    push Not at h
    have heq : ∑ i : Fin c, β i = ∑ i : Fin c, α i :=
      le_antisymm (Finset.sum_le_sum fun i _ => h i) hle
    have hall : ∀ i ∈ (Finset.univ : Finset (Fin c)), β i = α i :=
      (Finset.sum_eq_sum_iff_of_le (fun i _ => h i)).mp heq
    exact hne (funext fun i => (hall i (Finset.mem_univ i)).symm)
  obtain ⟨i, hi⟩ := hex
  exact tPow_smul_mkMod_zero_of_lt t a α β hi

lemma tPow_smul_mem_poleFilt_zero {c : ℕ} (t : Fin c → A) (N : ℕ)
    (β : Fin c → ℕ) (hβ : multiDeg β = N)
    (z : localCohomMod A t) (hz : z ∈ poleFilt A t (Int.ofNat N)) :
    tPow t β • z ∈ poleFilt A t 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨a, α, hα, rfl⟩
    by_cases heq : α = β
    · subst heq
      rw [tPow_smul_mkMod_self]
      exact mkMod_mem_poleFilt t a 0 (by simp [multiDeg])
    · rw [tPow_smul_mkMod_zero_of_ne t a (hβ ▸ hα) heq]
      exact Submodule.zero_mem _
  · rw [smul_zero]; exact Submodule.zero_mem _
  · intro u v _ _ hu hv
    rw [smul_add]; exact Submodule.add_mem _ hu hv
  · intro r u _ hu
    rw [smul_comm]; exact Submodule.smul_mem _ r hu

lemma tPow_smul_eq_zero_of_lt_deg {c : ℕ} (t : Fin c → A) (N : ℕ)
    (β : Fin c → ℕ) (hβ : multiDeg β = N)
    (z : localCohomMod A t) (hz : z ∈ poleFilt A t (Int.ofNat N - 1)) :
    tPow t β • z = 0 := by
  cases N with
  | zero =>
    change z ∈ poleFilt A t (Int.negSucc 0) at hz
    rw [poleFilt, Submodule.mem_bot] at hz
    rw [hz, smul_zero]
  | succ M =>
    have hsub : Int.ofNat (M + 1) - 1 = Int.ofNat M := by
      change ((M + 1 : ℕ) : ℤ) - 1 = (M : ℤ); omega
    rw [hsub] at hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨a, α, hα, rfl⟩
      have hne : α ≠ β := fun h => by rw [h, hβ] at hα; omega
      exact tPow_smul_mkMod_zero_of_ne t a (by omega) hne
    · exact smul_zero _
    · intro u v _ _ hu hv; rw [smul_add, hu, hv, add_zero]
    · intro r u _ hu; rw [smul_comm, hu, smul_zero]

/-- The ideal `I = (t_0, …, t_{c-1}) ⊆ A`. -/
def seqIdeal {c : ℕ} (t : Fin c → A) : Ideal A :=
  Ideal.span (Set.range t)

lemma seqIdeal_eq_powIdeal_one {c : ℕ} (t : Fin c → A) :
    seqIdeal t = powIdeal t Finset.univ (fun _ => 1) := by
  unfold seqIdeal powIdeal
  congr 1
  ext x
  simp

/-- Degree-0 identification `(A ⧸ seqIdeal t) ≃ₗ[A] poleFilt A t 0`. -/
def degZeroEquiv {c : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t) :
    (A ⧸ seqIdeal t) ≃ₗ[A] poleFilt A t 0 := by
  let f : A →ₗ[A] poleFilt A t 0 :=
    { toFun := fun a => ⟨mkMod t a 0, mkMod_mem_poleFilt t a 0 (by simp [multiDeg])⟩
      map_add' := fun a b => Subtype.ext (mkMod_add t a b 0)
      map_smul' := fun r a => Subtype.ext (by
        change mkMod t (r * a) 0 = r • mkMod t a 0
        exact (mkMod_smul t r a 0).symm) }
  have hker : LinearMap.ker f = seqIdeal t := by
    ext a
    rw [LinearMap.mem_ker, Subtype.ext_iff]
    change mkMod t a 0 = 0 ↔ a ∈ seqIdeal t
    rw [mkMod_eq_zero_iff_pf hreg a 0, seqIdeal_eq_powIdeal_one]
    rfl
  have hsurj : Function.Surjective f := by
    rintro ⟨z, hz⟩
    have hmem : z ∈ LinearMap.range ((poleFilt A t 0).subtype.comp f) := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨a, α, hα, rfl⟩
        have hα0 : α = 0 := by
          funext i
          have hle : α i ≤ multiDeg α := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          have hαz : multiDeg α = 0 := Nat.le_zero.mp hα
          change α i = 0
          omega
        subst hα0
        exact ⟨a, rfl⟩
      · exact Submodule.zero_mem _
      · intro u v _ _ hu hv; exact Submodule.add_mem _ hu hv
      · intro r u _ hu; exact Submodule.smul_mem _ r hu
    obtain ⟨a, ha⟩ := hmem
    exact ⟨a, Subtype.ext ha⟩
  let qf : (A ⧸ seqIdeal t) →ₗ[A] poleFilt A t 0 :=
    Submodule.liftQ (seqIdeal t) f (by rw [← hker])
  refine LinearEquiv.ofBijective qf ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hker, Submodule.mkQ_map_self]
  · intro y
    obtain ⟨a, rfl⟩ := hsurj y
    exact ⟨Submodule.Quotient.mk a, rfl⟩

lemma degZeroEquiv_mk {c : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t) (a : A) :
    (degZeroEquiv hreg (Submodule.Quotient.mk a)).1 = mkMod t a 0 := rfl

lemma degZeroEquiv_symm_mkMod {c : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t) (a : A)
    (h0 : mkMod t a 0 ∈ poleFilt A t 0) :
    (degZeroEquiv hreg).symm ⟨mkMod t a 0, h0⟩ = Submodule.Quotient.mk a := by
  apply (degZeroEquiv hreg).injective
  rw [LinearEquiv.apply_symm_apply]
  exact Subtype.ext rfl

/-- Multi-indices of total degree `N` (finite!). -/
abbrev MultiIdx (c N : ℕ) : Type :=
  { α : Fin c → ℕ // multiDeg α = N }

instance instFiniteMultiIdx (c N : ℕ) : Finite (MultiIdx c N) := by
  let emb : MultiIdx c N → (Fin c → Fin (N + 1)) := fun α i =>
    ⟨α.1 i, by
      have hle : α.1 i ≤ multiDeg α.1 :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega⟩
  have hinj : Function.Injective emb := fun α β h => Subtype.ext (funext fun i => by
    have := congrArg Fin.val (congrFun h i)
    exact this)
  exact Finite.of_injective emb hinj

/-- Associated graded model at degree `N : ℕ`: functions `MultiIdx c N → (A ⧸ seqIdeal t)`. -/
abbrev GrMod (A : Type u) [CommRing A] {c : ℕ} (t : Fin c → A) (N : ℕ) : Type u :=
  MultiIdx c N → (A ⧸ seqIdeal t)

/-- Surjective `A`-linear coordinate projection `poleFilt A t N →ₗ[A] GrMod A t N`. -/
def coordProj {c : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t) (N : ℕ) :
    poleFilt A t (Int.ofNat N) →ₗ[A] GrMod A t N where
  toFun z α := (degZeroEquiv hreg).symm ⟨tPow t α.1 • z.1, tPow_smul_mem_poleFilt_zero t N α.1 α.2 z.1 z.2⟩
  map_add' x y := by
    funext α
    have h : (⟨tPow t α.1 • (x + y).1, tPow_smul_mem_poleFilt_zero t N α.1 α.2 (x + y).1 (x + y).2⟩ :
        poleFilt A t 0) =
      ⟨tPow t α.1 • x.1, tPow_smul_mem_poleFilt_zero t N α.1 α.2 x.1 x.2⟩ +
      ⟨tPow t α.1 • y.1, tPow_smul_mem_poleFilt_zero t N α.1 α.2 y.1 y.2⟩ :=
      Subtype.ext (smul_add _ _ _)
    rw [h, map_add]
    rfl
  map_smul' r x := by
    funext α
    have h : (⟨tPow t α.1 • (r • x).1, tPow_smul_mem_poleFilt_zero t N α.1 α.2 (r • x).1 (r • x).2⟩ :
        poleFilt A t 0) =
      r • ⟨tPow t α.1 • x.1, tPow_smul_mem_poleFilt_zero t N α.1 α.2 x.1 x.2⟩ :=
      Subtype.ext (smul_comm _ _ _)
    rw [h, map_smul]
    rfl

lemma coordProj_mkMod_self {c : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t) (N : ℕ)
    (a : A) (α : MultiIdx c N) :
    coordProj hreg N ⟨mkMod t a α.1, mkMod_mem_poleFilt t a α.1 (le_of_eq α.2)⟩ α =
      Submodule.Quotient.mk a := by
  change (degZeroEquiv hreg).symm
      ⟨tPow t α.1 • mkMod t a α.1,
        tPow_smul_mem_poleFilt_zero t N α.1 α.2 (mkMod t a α.1)
          (mkMod_mem_poleFilt t a α.1 (le_of_eq α.2))⟩ = _
  have h : (⟨tPow t α.1 • mkMod t a α.1,
        tPow_smul_mem_poleFilt_zero t N α.1 α.2 (mkMod t a α.1)
          (mkMod_mem_poleFilt t a α.1 (le_of_eq α.2))⟩ : poleFilt A t 0) =
      ⟨mkMod t a 0, mkMod_mem_poleFilt t a 0 (by simp [multiDeg])⟩ :=
    Subtype.ext (tPow_smul_mkMod_self t a α.1)
  rw [h, degZeroEquiv_symm_mkMod]

lemma coordProj_mkMod_ne {c : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t) (N : ℕ)
    (a : A) (α : Fin c → ℕ) (hα : multiDeg α ≤ N) (β : MultiIdx c N) (hne : α ≠ β.1) :
    coordProj hreg N ⟨mkMod t a α, mkMod_mem_poleFilt t a α hα⟩ β = 0 := by
  change (degZeroEquiv hreg).symm
      ⟨tPow t β.1 • mkMod t a α,
        tPow_smul_mem_poleFilt_zero t N β.1 β.2 (mkMod t a α)
          (mkMod_mem_poleFilt t a α hα)⟩ = 0
  have h : (⟨tPow t β.1 • mkMod t a α,
        tPow_smul_mem_poleFilt_zero t N β.1 β.2 (mkMod t a α)
          (mkMod_mem_poleFilt t a α hα)⟩ : poleFilt A t 0) = 0 :=
    Subtype.ext (tPow_smul_mkMod_zero_of_ne t a (β.2.symm ▸ hα) hne)
  rw [h, map_zero]

lemma coordProj_surjective {c : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t) (N : ℕ) :
    Function.Surjective (coordProj hreg N) := by
  classical
  let _ : Fintype (MultiIdx c N) := Fintype.ofFinite (MultiIdx c N)
  intro f
  have hlift : ∀ α : MultiIdx c N, ∃ a : A, Submodule.Quotient.mk a = f α :=
    fun α => Submodule.Quotient.mk_surjective (seqIdeal t) (f α)
  choose a ha using hlift
  let z : poleFilt A t (Int.ofNat N) :=
    ∑ α : MultiIdx c N, ⟨mkMod t (a α) α.1, mkMod_mem_poleFilt t (a α) α.1 (le_of_eq α.2)⟩
  refine ⟨z, ?_⟩
  funext β
  change (coordProj hreg N (∑ α : MultiIdx c N, _)) β = f β
  rw [map_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single β]
  · rw [coordProj_mkMod_self, ha β]
  · intro α _ hne
    exact coordProj_mkMod_ne hreg N (a α) α.1 (le_of_eq α.2) β (fun h => hne (Subtype.ext h))
  · intro h; exact absurd (Finset.mem_univ β) h

lemma mkMod_mem_poleFilt_pred_of_mem_seqIdeal {c : ℕ} (t : Fin c → A) (N : ℕ)
    (a : A) (ha : a ∈ seqIdeal t) (α : MultiIdx c N) :
    mkMod t a α.1 ∈ poleFilt A t (Int.ofNat N - 1) := by
  rw [seqIdeal] at ha
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨i, rfl⟩
    rw [show t i = t i * 1 from (mul_one _).symm, ← mkMod_smul]
    cases hαi : α.1 i with
    | zero =>
      rw [mkMod_mul_t_zero t 1 α.1 i hαi]
      exact Submodule.zero_mem _
    | succ k =>
      rw [mkMod_mul_t_succ t 1 α.1 i k hαi]
      have hNpos : 1 ≤ N := by
        have hle : α.1 i ≤ multiDeg α.1 :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      cases N with
      | zero => omega
      | succ M =>
        have hsub : Int.ofNat (M + 1) - 1 = Int.ofNat M := by
          change ((M + 1 : ℕ) : ℤ) - 1 = (M : ℤ); omega
        rw [hsub]
        refine mkMod_mem_poleFilt t 1 _ ?_
        have hdeg : multiDeg (Function.update α.1 i k) + 1 = multiDeg α.1 := by
          unfold multiDeg
          rw [← Finset.add_sum_erase Finset.univ (Function.update α.1 i k) (Finset.mem_univ i),
              ← Finset.add_sum_erase Finset.univ α.1 (Finset.mem_univ i),
              Function.update_self, hαi]
          have hs : ∑ j ∈ Finset.univ.erase i, Function.update α.1 i k j =
              ∑ j ∈ Finset.univ.erase i, α.1 j :=
            Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) k α.1
          rw [hs]; omega
        have := α.2
        omega
  · rw [mkMod_zero_num]; exact Submodule.zero_mem _
  · intro u v _ _ hu hv; rw [mkMod_add]; exact Submodule.add_mem _ hu hv
  · intro r u _ hu; rw [smul_eq_mul, ← mkMod_smul]; exact Submodule.smul_mem _ r hu

/-- Exact kernel characterization: `coordProj N z = 0 ↔ z.1 ∈ poleFilt A t (N - 1)`. -/
theorem coordProj_eq_zero_iff {c : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t) (N : ℕ)
    (z : poleFilt A t (Int.ofNat N)) :
    coordProj hreg N z = 0 ↔ z.1 ∈ poleFilt A t (Int.ofNat N - 1) := by
  classical
  let _ : Fintype (MultiIdx c N) := Fintype.ofFinite (MultiIdx c N)
  constructor
  · intro h0
    -- Write `z.1` as `(∑ α : MultiIdx c N, mkMod t (coeff α) α.1) + r` with `r ∈ poleFilt (N - 1)`.
    have hdecomp : ∀ w : localCohomMod A t, w ∈ poleFilt A t (Int.ofNat N) →
        ∃ (coeff : MultiIdx c N → A) (r : localCohomMod A t),
          r ∈ poleFilt A t (Int.ofNat N - 1) ∧
          w = (∑ α : MultiIdx c N, mkMod t (coeff α) α.1) + r := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨a, α, hα, rfl⟩
        by_cases heq : multiDeg α = N
        · let α₀ : MultiIdx c N := ⟨α, heq⟩
          refine ⟨fun β => if β = α₀ then a else 0, 0, Submodule.zero_mem _, ?_⟩
          rw [add_zero, Finset.sum_eq_single α₀]
          · simp [α₀]
          · intro β _ hne; simp [hne, mkMod_zero_num]
          · intro h; exact absurd (Finset.mem_univ α₀) h
        · refine ⟨fun _ => 0, mkMod t a α, ?_, ?_⟩
          · cases N with
            | zero => omega
            | succ M =>
              have hsub : Int.ofNat (M + 1) - 1 = Int.ofNat M := by
                change ((M + 1 : ℕ) : ℤ) - 1 = (M : ℤ); omega
              rw [hsub]
              exact mkMod_mem_poleFilt t a α (by omega)
          · simp [mkMod_zero_num]
      · exact ⟨fun _ => 0, 0, Submodule.zero_mem _, by simp [mkMod_zero_num]⟩
      · intro u v _ _ ⟨c₁, r₁, hr₁, hu⟩ ⟨c₂, r₂, hr₂, hv⟩
        refine ⟨fun α => c₁ α + c₂ α, r₁ + r₂, Submodule.add_mem _ hr₁ hr₂, ?_⟩
        rw [hu, hv]
        simp_rw [mkMod_add, Finset.sum_add_distrib]
        abel
      · intro s u _ ⟨c₁, r₁, hr₁, hu⟩
        refine ⟨fun α => s * c₁ α, s • r₁, Submodule.smul_mem _ s hr₁, ?_⟩
        rw [hu, smul_add, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun α _ => mkMod_smul t s (c₁ α) α.1
    obtain ⟨coeff, r, hr, hzw⟩ := hdecomp z.1 z.2
    -- Apply `coordProj` to deduce `coeff β ∈ seqIdeal t` for every `β : MultiIdx c N`!
    have hcoeff_mem : ∀ β : MultiIdx c N, coeff β ∈ seqIdeal t := by
      intro β
      have hβ : coordProj hreg N z β = 0 := congrFun h0 β
      have htz : tPow t β.1 • z.1 = mkMod t (coeff β) 0 := by
        rw [hzw, smul_add, Finset.smul_sum, tPow_smul_eq_zero_of_lt_deg t N β.1 β.2 r hr, add_zero]
        rw [Finset.sum_eq_single β]
        · exact tPow_smul_mkMod_self t (coeff β) β.1
        · intro α _ hne
          exact tPow_smul_mkMod_zero_of_ne t (coeff α) (by rw [α.2, β.2])
            (fun h => hne (Subtype.ext h))
        · intro h; exact absurd (Finset.mem_univ β) h
      have hq : (Submodule.Quotient.mk (coeff β) : A ⧸ seqIdeal t) = 0 := by
        rw [← hβ]
        change Submodule.Quotient.mk (coeff β) =
          (degZeroEquiv hreg).symm ⟨tPow t β.1 • z.1, _⟩
        have heq : (⟨tPow t β.1 • z.1, tPow_smul_mem_poleFilt_zero t N β.1 β.2 z.1 z.2⟩ :
            poleFilt A t 0) =
          ⟨mkMod t (coeff β) 0, mkMod_mem_poleFilt t (coeff β) 0 (by simp [multiDeg])⟩ :=
          Subtype.ext htz
        rw [heq, degZeroEquiv_symm_mkMod]
      exact (Submodule.Quotient.mk_eq_zero (seqIdeal t)).mp hq
    rw [hzw]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun β _ => ?_) hr
    exact mkMod_mem_poleFilt_pred_of_mem_seqIdeal t N (coeff β) (hcoeff_mem β) β
  · intro hz
    funext β
    change (degZeroEquiv hreg).symm ⟨tPow t β.1 • z.1, _⟩ = 0
    have h : (⟨tPow t β.1 • z.1, tPow_smul_mem_poleFilt_zero t N β.1 β.2 z.1 z.2⟩ :
        poleFilt A t 0) = 0 :=
      Subtype.ext (tPow_smul_eq_zero_of_lt_deg t N β.1 β.2 z.1 hz)
    rw [h, map_zero]

end PermRegularPoleFilt

end HodgeComputer.CechDeRham


