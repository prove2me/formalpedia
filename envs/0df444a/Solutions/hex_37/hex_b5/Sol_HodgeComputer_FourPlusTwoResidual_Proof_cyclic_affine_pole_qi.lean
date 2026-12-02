-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.cyclic_affine_pole_qi
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:02:35.506735+00:00
-- url     : https://prove2.me/submissions/36cba5ad-62ec-4dbf-8eba-9a4186587ef4

import Definitions.hex_74.hex_52.Def_HodgeComputerFPT_Cyclic_SmoothLocalHelper

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open HodgeComputer.CechDeRham

namespace FptCyclicHomotopy

universe u

section AffinePoleOrderWrapper

variable {K : Type u} [Field K] [CharZero K]

omit [CharZero K] in
private lemma interiorContraction_deRhamAlgMap_abstract {R S : Type u} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (g : R →ₐ[K] S)
    (φR : KaehlerDifferential K R →ₗ[R] R) (φS : KaehlerDifferential K S →ₗ[S] S)
    (hcoord : ∀ ω : KaehlerDifferential K R, φS (kaehlerMap g ω) = g (φR ω))
    (x : DeRhamAlg K R) :
    interiorContraction φS (deRhamAlgMap g x) = deRhamAlgMap g (interiorContraction φR x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap b =>
    rw [deRhamAlgMap_algebraMap, interiorContraction_algebraMap, interiorContraction_algebraMap,
        map_zero]
  | ι ω =>
    rw [deRhamAlgMap_ι, interiorContraction_ι, interiorContraction_ι, deRhamAlgMap_algebraMap,
        hcoord ω]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | mul x y hx hy =>
    rw [map_mul, interiorContraction_mul, interiorContraction_mul, map_add, map_mul, map_mul,
        hx, hy, deRhamAlgMap_parity]

omit [CharZero K] in
private lemma deRhamAlgMap_smul_abstract {R S : Type u} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (g : R →ₐ[K] S) (r : R) (x : DeRhamAlg K R) :
    deRhamAlgMap g (r • x) = g r • deRhamAlgMap g x := by
  rw [Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap, ← Algebra.smul_def]

omit [CharZero K] in
private lemma poleDiff_smul_cancel_abstract {B : Type u} [CommRing B] [Algebra K B]
    (hB hInv : B) (hh : hB * hInv = 1) (c : K) (m : ℕ) (u2 : B)
    (a b : DeRhamAlg K B) (hab : u2 • a = hB • b) :
    (algebraMap K B c * hInv ^ (m + 1) * u2) • a = hInv ^ m • c • b := by
  rw [mul_smul, mul_smul, hab, smul_smul, smul_smul, pow_succ, mul_assoc, mul_assoc,
      mul_comm hInv hB, hh, mul_one, mul_smul, algebraMap_smul B c, smul_comm]

omit [CharZero K] in
private lemma pole_lie_mul_abstract {B : Type u} [CommRing B] [Algebra K B]
    (φ : KaehlerDifferential K B →ₗ[B] B) (u hm : B) (c : K)
    (ω y : DeRhamAlg K B) (h1 : ω = hm • y)
    (hLhm : u • lieDeriv φ (algebraMap B (DeRhamAlg K B) hm) = -c • algebraMap B (DeRhamAlg K B) hm) :
    u • lieDeriv φ ω = -c • ω + hm • (u • lieDeriv φ y) := by
  conv_lhs => rw [h1, Algebra.smul_def hm]
  rw [lieDeriv_mul, smul_add, ← smul_mul_assoc, hLhm, smul_mul_assoc,
      ← Algebra.smul_def hm, ← h1, ← Algebra.smul_def hm, smul_comm u hm]

omit [CharZero K] in
private lemma pole_term2_abstract {B : Type u} [CommRing B] [Algebra K B]
    (hB hInv : B) (hh : hB * hInv = 1) (m : ℕ) (hm : 1 ≤ m)
    (lhs p z : DeRhamAlg K B) (hstep : lhs = p + hB • z) :
    hInv ^ m • lhs = hInv ^ m • p + hInv ^ (m - 1) • z := by
  rw [hstep, smul_add, smul_smul, show m = (m - 1) + 1 by omega, pow_succ, mul_assoc,
      mul_comm hInv hB, hh, mul_one, Nat.add_sub_cancel]

omit [CharZero K] in
private lemma pole_combine_zero_abstract {B : Type u} [CommRing B] [Algebra K B]
    (c : K) (ω a b z : DeRhamAlg K B) (h1 : a = -c • ω + b) (h2 : b = ω + z) :
    a = (1 - c) • ω + z := by
  rw [h1, h2, sub_smul, one_smul, neg_smul]; abel

omit [CharZero K] in
private lemma pole_combine_succ_abstract {B : Type u} [CommRing B] [Algebra K B]
    (c : K) (ω p q a b z : DeRhamAlg K B)
    (hsplit : p + q = ω) (h1 : a = -c • ω + b) (h2 : b = p + z) :
    q + a = (1 - c) • ω + z := by
  rw [h1, h2, sub_smul, one_smul, neg_smul, ← hsplit]; abel

omit [CharZero K] in
private lemma pole_final_scale_abstract {B : Type u} [CommRing B] [Algebra K B]
    (a b c : DeRhamAlg K B) (k : K) (hk : k ≠ 0) (hm : B) (hbc : a = k • b + hm • c) :
    k⁻¹ • a - b = hm • (k⁻¹ • c) := by
  rw [hbc, smul_add, smul_smul, inv_mul_cancel₀ hk, one_smul, add_sub_cancel_left, smul_comm]

/-! ### Part 4c: Zariski Pole-Order Filtration, Contracting Homotopy & Affine Quasi-Iso -/

section AffinePoleOrder

variable {A Ah : Type u} [CommRing A] [CommRing Ah] [Algebra K A] [Algebra K Ah]
variable {h : A} {r : ℕ} (D : SmoothCoordData K A h r)
variable (f : A →ₐ[K] Ah) (hLoc : @IsLocalization.Away A _ h Ah _ f.toRingHom.toAlgebra)
variable (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)

/-- Inverse `h⁻¹` in `CubicExt (f h)` from `IsLocalization.Away h Ah`. -/
private def hInvB : CubicExt (f h) := by
  letI : Algebra A Ah := f.toRingHom.toAlgebra
  haveI : IsLocalization.Away h Ah := hLoc
  exact CubicExt.ofBase (K := K) (IsLocalization.Away.invSelf (S := Ah) h)

omit [CharZero K] in
private lemma hB_mul_hInvB :
    CubicExt.ofBase (K := K) (f h) * hInvB f hLoc = 1 := by
  let : Algebra A Ah := f.toRingHom.toAlgebra
  have : IsLocalization.Away h Ah := hLoc
  rw [hInvB, ← map_mul]
  have h1 : f h * IsLocalization.Away.invSelf (S := Ah) h = 1 :=
    IsLocalization.Away.mul_invSelf h
  rw [h1, map_one]

omit [CharZero K] in
private lemma deckAut_hInvB :
    CubicExt.deckAut (K := K) (h := f h) ζ (zeta_cube hζ) (hInvB f hLoc) = hInvB f hLoc :=
  CubicExt.deckAut_ofBase _ _ _

/-- Pullback of `SmoothCoordData` along `f : A →ₐ[K] Ah`. -/
private def locSmooth : SmoothCoordData K Ah (f h) r :=
  D.localize (Submonoid.powers h) f hLoc

private lemma loc_kaehler_cubicBasis (idx : Option (Fin r)) :
    kaehlerMap (CubicExt.map f) (D.cubicBasis idx) = (locSmooth D f hLoc).cubicBasis idx := by
  cases idx with
  | none =>
    rw [D.cubicBasis_none, (locSmooth D f hLoc).cubicBasis_none, kaehlerMap_D, CubicExt.map_uElem]
  | some i =>
    rw [D.cubicBasis_some i, (locSmooth D f hLoc).cubicBasis_some i, kaehlerMap_D,
        CubicExt.map_ofBase]
    rfl

private lemma loc_interiorContraction (x : DeRhamAlg K (CubicExt h)) :
    interiorContraction (locSmooth D f hLoc).coordU (deRhamAlgMap (CubicExt.map f) x) =
      deRhamAlgMap (CubicExt.map f) (interiorContraction D.coordU x) := by
  have hcoord : ∀ ω : KaehlerDifferential K (CubicExt h),
      (locSmooth D f hLoc).coordU (kaehlerMap (CubicExt.map f) ω) =
        CubicExt.map f (D.coordU ω) := fun ω => by
    have hrep := (D.cubicBasis.sum_repr ω).symm
    rw [hrep, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [kaehlerMap_smul, map_smul, map_smul, loc_kaehler_cubicBasis D f hLoc idx,
        smul_eq_mul, smul_eq_mul, map_mul]
    cases idx with
    | none =>
      rw [D.cubicBasis_none, (locSmooth D f hLoc).cubicBasis_none,
          D.coordU_du, (locSmooth D f hLoc).coordU_du, map_one]
    | some i =>
      rw [D.cubicBasis_some i, (locSmooth D f hLoc).cubicBasis_some i,
          D.coordU_ds i, (locSmooth D f hLoc).coordU_ds i, map_zero, mul_zero]
  exact interiorContraction_deRhamAlgMap_abstract (CubicExt.map f) D.coordU
    (locSmooth D f hLoc).coordU hcoord x

private lemma loc_projKer (x : DeRhamAlg K (CubicExt h)) :
    projKer (locSmooth D f hLoc).coordU
        (KaehlerDifferential.D K (CubicExt (f h)) CubicExt.uElem)
        (deRhamAlgMap (CubicExt.map f) x) =
      deRhamAlgMap (CubicExt.map f)
        (projKer D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) x) := by
  have h1 := projKer_add_wedge_contraction (locSmooth D f hLoc).coordU
    (KaehlerDifferential.D K (CubicExt (f h)) CubicExt.uElem) (deRhamAlgMap (CubicExt.map f) x)
  have h2 := congrArg (deRhamAlgMap (CubicExt.map f))
    (projKer_add_wedge_contraction D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) x)
  rw [map_add, map_mul, deRhamAlgMap_ι, kaehlerMap_D, CubicExt.map_uElem,
      ← loc_interiorContraction D f hLoc x] at h2
  exact add_right_cancel (h1.trans h2.symm)

private lemma loc_lieDeriv (x : DeRhamAlg K (CubicExt h)) :
    lieDeriv (locSmooth D f hLoc).coordU (deRhamAlgMap (CubicExt.map f) x) =
      deRhamAlgMap (CubicExt.map f) (lieDeriv D.coordU x) := by
  rw [lieDeriv_apply, lieDeriv_apply, map_add, ← deRhamAlgMap_totalDiff,
      loc_interiorContraction, loc_interiorContraction, deRhamAlgMap_totalDiff]

include D hLoc in
/-- `deRhamAlgMap (CubicExt.map f)` is injective whenever `h` is a non-zero-divisor in `A`! -/
lemma deRhamAlgMap_cubicMap_injective
    (hreg : ∀ a : A, h * a = 0 → a = 0) :
    Function.Injective (deRhamAlgMap (CubicExt.map (h := h) f)) := by
  let : Algebra A Ah := f.toRingHom.toAlgebra
  have : IsLocalization.Away h Ah := hLoc
  have hM : Submonoid.powers h ≤ nonZeroDivisors A := by
    rintro x ⟨n, rfl⟩
    rw [mem_nonZeroDivisors_iff]
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · induction n generalizing a with
      | zero => simpa using ha
      | succ k ih =>
        dsimp only at ha
        rw [pow_succ, mul_assoc] at ha
        exact hreg a (ih (h * a) ha)
    · induction n generalizing a with
      | zero => simpa using ha
      | succ k ih =>
        dsimp only at ha
        rw [pow_succ, ← mul_assoc] at ha
        exact ih a (hreg (a * h ^ k) (by rw [mul_comm]; exact ha))
  have hf_inj : Function.Injective f := IsLocalization.injective Ah hM
  have hmap_inj : Function.Injective (CubicExt.map (h := h) f) := fun x y hxy => by
    apply CubicExt.ext
    · exact hf_inj (congrArg CubicExt.p0 hxy)
    · exact hf_inj (congrArg CubicExt.p1 hxy)
    · exact hf_inj (congrArg CubicExt.p2 hxy)
  exact deRhamAlgMap_injective_of_basis D.cubicBasis (locSmooth D f hLoc).cubicBasis
    (CubicExt.map (h := h) f) hmap_inj (loc_kaehler_cubicBasis D f hLoc)

/-- The pole-order filtration `F_m` on the `ζ`-eigenspace of `Ω^p_{CubicExt (f h) / K}`:
`ω ∈ F_m` iff `ω = (h⁻¹)^m • loc(y)` for some `ζ`-eigenform `y ∈ Ω^p_{CubicExt h / K}[ζ]`. -/
def poleFiltration (m p : ℕ) :
    Submodule K (eigenSubmodule (deRhamComplex K (CubicExt (f h)))
      (deckDeRhamChain ζ hζ) ζ (Int.ofNat p)) where
  carrier := { ω | ∃ y ∈ ⋀[CubicExt h]^p (KaehlerDifferential K (CubicExt h)),
    deckDeRhamAlg ζ hζ y = ζ • y ∧
    ω.1.1 = (hInvB f hLoc) ^ m • deRhamAlgMap (CubicExt.map f) y }
  zero_mem' := ⟨0, Submodule.zero_mem _, by simp, by
    change (0 : DeRhamAlg K (CubicExt (f h))) = _
    simp⟩
  add_mem' := by
    rintro ω₁ ω₂ ⟨y₁, hy₁, he₁, h1⟩ ⟨y₂, hy₂, he₂, h2⟩
    refine ⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, by rw [map_add, he₁, he₂, smul_add], ?_⟩
    change ω₁.1.1 + ω₂.1.1 = _
    rw [h1, h2, map_add, smul_add]
  smul_mem' := by
    rintro k ω ⟨y, hy, he, h1⟩
    refine ⟨k • y, by
        rw [← algebraMap_smul (CubicExt h) k y]
        exact Submodule.smul_mem _ (algebraMap K (CubicExt h) k) hy,
      by rw [map_smul, he, smul_comm], ?_⟩
    change k • ω.1.1 = _
    rw [h1, map_smul, smul_comm]

omit [CharZero K] in
lemma poleFiltration_mono (m p : ℕ) :
    poleFiltration f hLoc ζ hζ m p ≤ poleFiltration f hLoc ζ hζ (m + 1) p := by
  rintro ω ⟨y, hy, he, h1⟩
  refine ⟨CubicExt.ofBase (K := K) h • y, Submodule.smul_mem _ _ hy, ?_, ?_⟩
  · rw [deckDeRhamAlg_smul, CubicExt.deckAut_ofBase, he, smul_comm]
  · conv_rhs =>
      rw [Algebra.smul_def, Algebra.smul_def (CubicExt.ofBase (K := K) (h := h) h),
          map_mul, deRhamAlgMap_algebraMap, CubicExt.map_ofBase,
          ← mul_assoc, ← map_mul, pow_succ, mul_assoc,
          mul_comm (hInvB f hLoc), hB_mul_hInvB, mul_one, ← Algebra.smul_def]
    exact h1

omit [CharZero K] in
lemma poleFiltration_le_of_le {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (p : ℕ) :
    poleFiltration f hLoc ζ hζ m₁ p ≤ poleFiltration f hLoc ζ hζ m₂ p := by
  induction hle with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (poleFiltration_mono f hLoc ζ hζ _ p)

include D in
/-- Every `ζ`-eigenform on `CubicExt (f h)` lies in `poleFiltration m p` for some `m : ℕ`! -/
lemma poleFiltration_exhaust (p : ℕ)
    (ω : eigenSubmodule (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ (Int.ofNat p)) :
    ∃ m : ℕ, ω ∈ poleFiltration f hLoc ζ hζ m p := by
  let : Algebra A Ah := f.toRingHom.toAlgebra
  have : IsLocalization.Away h Ah := hLoc
  let : Algebra (CubicExt h) (CubicExt (f h)) := (CubicExt.map (h := h) f).toRingHom.toAlgebra
  have hLocMap : IsLocalization (Submonoid.powers (CubicExt.ofBase (K := K) (h := h) h)) (CubicExt (f h)) := by
    have hL' := CubicExt.isLocalization_map_of_isLocalization (K := K) (h := h)
      (Submonoid.powers h) f hLoc
    have hmp : Submonoid.map ((CubicExt.ofBase (K := K) (h := h)).toRingHom.toMonoidHom)
        (Submonoid.powers h) = Submonoid.powers (CubicExt.ofBase (K := K) (h := h) h) := by
      ext x
      simp only [Submonoid.mem_map, Submonoid.mem_powers_iff, RingHom.toMonoidHom_eq_coe]
      constructor
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, (map_pow (CubicExt.ofBase (K := K) (h := h)) h n).symm⟩
      · rintro ⟨n, rfl⟩
        exact ⟨h ^ n, ⟨n, rfl⟩, map_pow (CubicExt.ofBase (K := K) (h := h)) h n⟩
    convert hL' using 1
    exact hmp.symm
  have : IsLocalization (Submonoid.powers (CubicExt.ofBase (K := K) (h := h) h)) (CubicExt (f h)) := hLocMap
  have hω_eig : deckDeRhamAlg ζ hζ ω.1.1 = ζ • ω.1.1 := by
    have h1 := (mem_eigenSubmodule_iff (deRhamComplex K (CubicExt (f h)))
      (deckDeRhamChain ζ hζ) ζ (Int.ofNat p) ω.1).mp ω.2
    exact congrArg Subtype.val h1
  -- Show any `x ∈ ⋀[Bh]^p` has `∃ m y ∈ ⋀[B]^p, x = hInvB^m • loc(y)` by `exteriorPower_basis_add_induction`!
  have hall : ∀ x ∈ ⋀[CubicExt (f h)]^p (KaehlerDifferential K (CubicExt (f h))),
      ∃ (m : ℕ) (y : DeRhamAlg K (CubicExt h)),
        y ∈ ⋀[CubicExt h]^p (KaehlerDifferential K (CubicExt h)) ∧
        x = (hInvB f hLoc) ^ m • deRhamAlgMap (CubicExt.map f) y := by
    intro x hx
    refine exteriorPower_basis_add_induction (locSmooth D f hLoc).cubicBasis p
      (fun t => ∃ (m : ℕ) (y : DeRhamAlg K (CubicExt h)),
        y ∈ ⋀[CubicExt h]^p (KaehlerDifferential K (CubicExt h)) ∧
        t = (hInvB f hLoc) ^ m • deRhamAlgMap (CubicExt.map f) y)
      ⟨0, 0, Submodule.zero_mem _, by simp⟩
      (fun t₁ t₂ ⟨m₁, y₁, hy₁, h1⟩ ⟨m₂, y₂, hy₂, h2⟩ => by
        refine ⟨m₁ + m₂,
          (CubicExt.ofBase (K := K) h) ^ m₂ • y₁ + (CubicExt.ofBase (K := K) h) ^ m₁ • y₂,
          Submodule.add_mem _ (Submodule.smul_mem _ _ hy₁) (Submodule.smul_mem _ _ hy₂), ?_⟩
        have hcancel : ∀ (a b : ℕ) (z : DeRhamAlg K (CubicExt h)),
            (hInvB f hLoc) ^ (a + b) • deRhamAlgMap (CubicExt.map f) ((CubicExt.ofBase (K := K) h) ^ b • z) =
            (hInvB f hLoc) ^ a • deRhamAlgMap (CubicExt.map f) z := fun a b z => by
          rw [Algebra.smul_def ((CubicExt.ofBase (K := K) (h := h) h) ^ b),
              map_mul, deRhamAlgMap_algebraMap, map_pow (CubicExt.map f), CubicExt.map_ofBase,
              ← Algebra.smul_def, smul_smul, pow_add, mul_assoc, ← mul_pow,
              mul_comm (hInvB f hLoc), hB_mul_hInvB, one_pow, mul_one]
        rw [h1, h2, map_add, smul_add, hcancel m₁ m₂ y₁, add_comm m₁ m₂, hcancel m₂ m₁ y₂])
      (fun c idx => by
        obtain ⟨⟨b, ⟨_, ⟨m, rfl⟩⟩⟩, hbc⟩ :=
          @IsLocalization.surj (CubicExt h) _
            (Submonoid.powers (CubicExt.ofBase (K := K) (h := h) h)) (CubicExt (f h)) _ _ hLocMap c
        have hc_eq : c = (hInvB f hLoc) ^ m * CubicExt.map f b := by
          have hbc' : c * (CubicExt.ofBase (K := K) (f h)) ^ m = CubicExt.map f b := by
            change c * CubicExt.map f ((CubicExt.ofBase (K := K) (h := h) h) ^ m) = CubicExt.map f b at hbc
            rwa [map_pow, CubicExt.map_ofBase] at hbc
          calc
            c = c * ((CubicExt.ofBase (K := K) (f h)) ^ m * (hInvB f hLoc) ^ m) := by
              rw [← mul_pow, hB_mul_hInvB, one_pow, mul_one]
            _ = (c * (CubicExt.ofBase (K := K) (f h)) ^ m) * (hInvB f hLoc) ^ m := by ring
            _ = (hInvB f hLoc) ^ m * CubicExt.map f b := by rw [hbc', mul_comm]
        let wB := ExteriorAlgebra.ιMulti (CubicExt h) p (D.cubicBasis ∘ idx)
        refine ⟨m, b • wB,
          Submodule.smul_mem _ b (ExteriorAlgebra.ιMulti_range _ p (Set.mem_range_self _)), ?_⟩
        have hloc_w : deRhamAlgMap (CubicExt.map f) wB =
            ExteriorAlgebra.ιMulti (CubicExt (f h)) p ((locSmooth D f hLoc).cubicBasis ∘ idx) := by
          rw [deRhamAlgMap_ιMulti]
          congr 1; funext k; exact loc_kaehler_cubicBasis D f hLoc (idx k)
        conv_rhs =>
          rw [Algebra.smul_def b, map_mul, deRhamAlgMap_algebraMap, hloc_w, ← Algebra.smul_def,
              smul_smul, ← hc_eq]) hx
  obtain ⟨m, y, hy, heq⟩ := hall ω.1.1 ω.1.2
  -- Project `y` to its `ζ`-eigenpart `y' := deckProjAlg ζ hζ ζ y`!
  have hloc_deck : ∀ z : DeRhamAlg K (CubicExt h),
      deckDeRhamAlg ζ hζ (deRhamAlgMap (CubicExt.map f) z) =
        deRhamAlgMap (CubicExt.map f) (deckDeRhamAlg ζ hζ z) := fun z => by
    change ((deRhamAlgMap _).comp (deRhamAlgMap _)) z = ((deRhamAlgMap _).comp (deRhamAlgMap _)) z
    rw [← deRhamAlgMap_comp, ← deRhamAlgMap_comp]
    have hcomp : (CubicExt.deckAut (K := K) (h := f h) ζ (zeta_cube hζ)).toAlgHom.comp (CubicExt.map f) =
        (CubicExt.map f).comp (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)).toAlgHom := by
      apply AlgHom.ext; intro t; apply CubicExt.ext <;> simp [CubicExt.map, CubicExt.deckAut]
    rw [hcomp]
  have hy'_mem : deckProjAlg ζ hζ ζ y ∈ ⋀[CubicExt h]^p (KaehlerDifferential K (CubicExt h)) := by
    change (3 : K)⁻¹ • (y + ζ ^ 2 • deckDeRhamAlg ζ hζ y +
      ζ • deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ y)) ∈ _
    have h1 := deRhamAlgMap_mem_exteriorPower (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)).toAlgHom hy
    have h2 := deRhamAlgMap_mem_exteriorPower (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)).toAlgHom h1
    have hKsmul : ∀ (k : K) {z : DeRhamAlg K (CubicExt h)},
        z ∈ ⋀[CubicExt h]^p (KaehlerDifferential K (CubicExt h)) →
        k • z ∈ ⋀[CubicExt h]^p (KaehlerDifferential K (CubicExt h)) := fun k z hz => by
      have : k • z = algebraMap K (CubicExt h) k • z := (algebraMap_smul (CubicExt h) k z).symm
      rw [this]; exact Submodule.smul_mem _ _ hz
    exact hKsmul _ (Submodule.add_mem _ (Submodule.add_mem _ hy (hKsmul _ h1)) (hKsmul _ h2))
  refine ⟨m, deckProjAlg ζ hζ ζ y, hy'_mem, deckProjAlg_eigen ζ hζ (zeta_cube hζ) y, ?_⟩
  have hproj_eq : deckProjAlg ζ hζ ζ ω.1.1 = ω.1.1 :=
    deckProjAlg_of_eq ζ hζ (zeta_cube hζ) hω_eig
  rw [← hproj_eq, heq]
  change (3 : K)⁻¹ • ((hInvB f hLoc) ^ m • deRhamAlgMap (CubicExt.map f) y +
    ζ ^ 2 • deckDeRhamAlg ζ hζ ((hInvB f hLoc) ^ m • deRhamAlgMap (CubicExt.map f) y) +
    ζ • deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ ((hInvB f hLoc) ^ m • deRhamAlgMap (CubicExt.map f) y))) = _
  simp only [deckDeRhamAlg_smul, map_pow, hloc_deck]
  rw [deckAut_hInvB f hLoc ζ hζ, deckAut_hInvB f hLoc ζ hζ,
      smul_comm (ζ ^ 2) ((hInvB f hLoc) ^ m), smul_comm ζ ((hInvB f hLoc) ^ m),
      ← smul_add, ← smul_add, smul_comm (3 : K)⁻¹ ((hInvB f hLoc) ^ m)]
  congr 1
  change (3 : K)⁻¹ • (deRhamAlgMap (CubicExt.map f) y +
      ζ ^ 2 • deRhamAlgMap (CubicExt.map f) (deckDeRhamAlg ζ hζ y) +
      ζ • deRhamAlgMap (CubicExt.map f) (deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ y))) = _
  simp only [deckProjAlg, LinearMap.coe_mk, AddHom.coe_mk, map_smul, map_add]

omit [CharZero K] in
/-- Differential of `hInvB`: `d(h⁻¹) = 3 (h⁻¹)² u² du` in `DeRhamAlg K (CubicExt (f h))`! -/
private lemma deRhamTotalDiff_hInvB :
    deRhamTotalDiff K (CubicExt (f h)) (algebraMap (CubicExt (f h)) _ (hInvB f hLoc)) =
      ((3 : CubicExt (f h)) * (hInvB f hLoc) ^ 2 * CubicExt.uElem ^ 2) •
        ExteriorAlgebra.ι (CubicExt (f h))
          (KaehlerDifferential.D K (CubicExt (f h)) CubicExt.uElem) := by
  have h1 : deRhamTotalDiff K (CubicExt (f h))
      (algebraMap (CubicExt (f h)) _ (CubicExt.ofBase (K := K) (f h) * hInvB f hLoc)) = 0 := by
    rw [hB_mul_hInvB, deRhamTotalDiff_algebraMap, Derivation.map_one_eq_zero, map_zero]
  rw [map_mul, deRhamTotalDiff_mul, AlgHom.commutes] at h1
  -- Multiply by `hInvB` on the left:
  have h2 := congrArg (algebraMap (CubicExt (f h)) _ (hInvB f hLoc) * ·) h1
  rw [mul_zero, mul_add,
      ← mul_assoc (algebraMap (CubicExt (f h)) _ (hInvB f hLoc))
        (algebraMap (CubicExt (f h)) _ (CubicExt.ofBase (K := K) (f h))),
      ← map_mul, mul_comm (hInvB f hLoc), hB_mul_hInvB, map_one, one_mul] at h2
  have h3 : deRhamTotalDiff K (CubicExt (f h)) (algebraMap (CubicExt (f h)) _ (hInvB f hLoc)) =
      -(algebraMap (CubicExt (f h)) _ (hInvB f hLoc) *
        (deRhamTotalDiff K (CubicExt (f h)) (algebraMap (CubicExt (f h)) _ (CubicExt.ofBase (K := K) (f h))) *
          algebraMap (CubicExt (f h)) _ (hInvB f hLoc))) :=
    eq_neg_of_add_eq_zero_right h2
  rw [h3, deRhamTotalDiff_algebraMap, SmoothCoordData.D_ofBase_h (K := K) (h := f h), map_smul,
      Algebra.smul_def, ← Algebra.commutes (hInvB f hLoc)]
  rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← neg_mul, ← map_neg, ← Algebra.smul_def]
  congr 1; ring

omit [CharZero K] in
private lemma deRhamTotalDiff_hInvB_pow (m : ℕ) :
    deRhamTotalDiff K (CubicExt (f h)) (algebraMap (CubicExt (f h)) _ ((hInvB f hLoc) ^ m)) =
      ((3 * (m : CubicExt (f h))) * (hInvB f hLoc) ^ (m + 1) * CubicExt.uElem ^ 2) •
        ExteriorAlgebra.ι (CubicExt (f h))
          (KaehlerDifferential.D K (CubicExt (f h)) CubicExt.uElem) := by
  induction m with
  | zero =>
    rw [pow_zero, deRhamTotalDiff_algebraMap, Derivation.map_one_eq_zero, map_zero]
    simp
  | succ k ih =>
    rw [pow_succ, map_mul, deRhamTotalDiff_mul, AlgHom.commutes, ih, deRhamTotalDiff_hInvB]
    rw [Algebra.smul_def, Algebra.smul_def, mul_assoc, ← Algebra.commutes (hInvB f hLoc),
        ← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul, ← add_mul, ← map_add, ← Algebra.smul_def]
    congr 1
    push_cast
    ring

include D in
/-- **Filtration Compatibility with `d`:** On the `ζ`-eigenspace, `d(F_m) ⊆ F_m`! -/
lemma poleFiltration_diff (m p : ℕ)
    {ω : eigenSubmodule (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ (Int.ofNat p)}
    (hω : ω ∈ poleFiltration f hLoc ζ hζ m p) :
    (eigenComplex (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ).d (Int.ofNat p) ω ∈
      poleFiltration f hLoc ζ hζ m (p + 1) := by
  obtain ⟨y, hy, heig, h1⟩ := hω
  obtain ⟨z, hz, hz_eq⟩ := u_sq_du_mul_mem_h D ζ hζ p hy heig
  -- `d(hInv^m • loc(y)) = 3m hInv^(m+1) (u² du) * loc(y) + hInv^m • loc(dy)`
  -- and `(u² du) * loc(y) = loc(h • z) = h_Bh • loc(z)`, cancelling one power of `hInv`!
  have hdy_mem : deRhamTotalDiff K (CubicExt h) y ∈
      ⋀[CubicExt h]^(p + 1) (KaehlerDifferential K (CubicExt h)) :=
    deRhamTotalDiff_mem_exteriorPower K (CubicExt h) hy
  have hdy_eig : deckDeRhamAlg ζ hζ (deRhamTotalDiff K (CubicExt h) y) =
      ζ • deRhamTotalDiff K (CubicExt h) y := by
    change deRhamAlgMap (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom (deRhamTotalDiff K (CubicExt h) y) = _
    rw [deRhamAlgMap_totalDiff]
    change deRhamTotalDiff K (CubicExt h) (deckDeRhamAlg ζ hζ y) = _
    rw [heig, map_smul]
  -- Project `z` to `ζ`-eigenspace (actually `3m • z + dy` already has `loc(3m z + dy)` = `ζ`-eigenvector,
  -- or just take `z' := deckProjAlg ζ hζ ζ z` since `h` is invariant!)
  have hz'_mem : deckProjAlg ζ hζ ζ z ∈
      ⋀[CubicExt h]^(p + 1) (KaehlerDifferential K (CubicExt h)) := by
    change (3 : K)⁻¹ • (z + ζ ^ 2 • deckDeRhamAlg ζ hζ z +
      ζ • deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ z)) ∈ _
    have ha1 := deRhamAlgMap_mem_exteriorPower (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)).toAlgHom hz
    have ha2 := deRhamAlgMap_mem_exteriorPower (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)).toAlgHom ha1
    have hKs : ∀ (k : K) {t : DeRhamAlg K (CubicExt h)},
        t ∈ ⋀[CubicExt h]^(p + 1) (KaehlerDifferential K (CubicExt h)) →
        k • t ∈ ⋀[CubicExt h]^(p + 1) (KaehlerDifferential K (CubicExt h)) := fun k t ht => by
      rw [← algebraMap_smul (CubicExt h) k t]; exact Submodule.smul_mem _ _ ht
    exact hKs _ (Submodule.add_mem _ (Submodule.add_mem _ hz (hKs _ ha1)) (hKs _ ha2))
  have hz'_eq : ((CubicExt.uElem (h := h)) ^ 2 •
        ExteriorAlgebra.ι (CubicExt h) (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem)) * y =
      CubicExt.ofBase (K := K) (h := h) h • deckProjAlg ζ hζ ζ z := by
    have hlu_eig : deckDeRhamAlg ζ hζ
        (((CubicExt.uElem (h := h)) ^ 2 •
          ExteriorAlgebra.ι (CubicExt h) (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem)) * y) =
        ζ • (((CubicExt.uElem (h := h)) ^ 2 •
          ExteriorAlgebra.ι (CubicExt h) (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem)) * y) := by
      have hζ3 := zeta_cube hζ
      rw [map_mul, deckDeRhamAlg_smul, map_pow, CubicExt.deckAut_uElem, deckDeRhamAlg_du ζ hζ,
          heig, smul_pow, smul_assoc, smul_comm ((CubicExt.uElem (h := h)) ^ 2) ζ, smul_smul,
          show ζ ^ 2 * ζ = 1 by rw [← pow_succ, hζ3], one_smul, mul_smul_comm]
    have hproj := congrArg (deckProjAlg ζ hζ ζ) hz_eq
    rw [deckProjAlg_of_eq ζ hζ (zeta_cube hζ) hlu_eig, deckProjAlg_smul_ofBase] at hproj
    exact hproj
  refine ⟨(3 * (m : K)) • deckProjAlg ζ hζ ζ z + deRhamTotalDiff K (CubicExt h) y, ?_, ?_, ?_⟩
  · refine Submodule.add_mem _ ?_ hdy_mem
    rw [← algebraMap_smul (CubicExt h) (3 * (m : K))]
    exact Submodule.smul_mem _ _ hz'_mem
  · rw [map_add, map_smul, deckProjAlg_eigen ζ hζ (zeta_cube hζ), hdy_eig, smul_add, smul_comm]
  · change deRhamTotalDiff K (CubicExt (f h)) ω.1.1 = _
    rw [h1, Algebra.smul_def ((hInvB f hLoc) ^ m), deRhamTotalDiff_mul, AlgHom.commutes,
        deRhamTotalDiff_hInvB_pow f hLoc m, ← deRhamAlgMap_totalDiff]
    have hloc_z := congrArg (deRhamAlgMap (CubicExt.map f)) hz'_eq
    rw [map_mul, Algebra.smul_def ((CubicExt.uElem (h := h)) ^ 2), map_mul, deRhamAlgMap_algebraMap,
        map_pow, CubicExt.map_uElem, deRhamAlgMap_ι, kaehlerMap_D, CubicExt.map_uElem,
        ← Algebra.smul_def, Algebra.smul_def (CubicExt.ofBase (K := K) (h := h) h),
        map_mul, deRhamAlgMap_algebraMap, CubicExt.map_ofBase, ← Algebra.smul_def] at hloc_z
    rw [map_add, map_smul, smul_add, ← Algebra.smul_def ((hInvB f hLoc) ^ m)]
    congr 1
    -- Match `(3m * hInv^(m+1) * u²) • ι(du) * loc(y)` with `hInv^m • (3m) • loc(z')`!
    have h3m_eq : (3 * (m : CubicExt (f h))) * (hInvB f hLoc) ^ (m + 1) * CubicExt.uElem ^ 2 =
        algebraMap K (CubicExt (f h)) (3 * (m : K)) * (hInvB f hLoc) ^ (m + 1) * CubicExt.uElem ^ 2 := by
      simp [map_mul, map_ofNat, map_natCast]
    rw [h3m_eq, smul_mul_assoc]
    exact poleDiff_smul_cancel_abstract (CubicExt.ofBase (K := K) (f h)) (hInvB f hLoc)
      (hB_mul_hInvB f hLoc) (3 * (m : K)) m (CubicExt.uElem (h := f h) ^ 2) _ _
      (by rw [← smul_mul_assoc]; exact hloc_z)

/-- **Zariski Pole-Order Contracting Homotopy Operator `H_m` (`m ≥ 1`):**
`H_m(ω) = (1 - 3m)⁻¹ • u • ι_u(ω)`, mapping `Ω^{p+1}[ζ] → Ω^p[ζ]` and preserving `F_m`! -/
def poleHomotopyOp (m p : ℕ) :
    eigenSubmodule (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ (Int.ofNat (p + 1)) →ₗ[K]
    eigenSubmodule (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ (Int.ofNat p) where
  toFun ω :=
    let res : (deRhamComplex K (CubicExt (f h))).obj (Int.ofNat p) :=
      ⟨(1 - 3 * (m : K))⁻¹ • (CubicExt.uElem • interiorContraction (locSmooth D f hLoc).coordU ω.1.1),
        by
          have hmem := interiorContraction_mem_exteriorPower (locSmooth D f hLoc).coordU ω.1.2
          have hmem2 := Submodule.smul_mem _ CubicExt.uElem hmem
          rw [← algebraMap_smul (CubicExt (f h)) (1 - 3 * (m : K))⁻¹]
          exact Submodule.smul_mem _ _ hmem2⟩
    ⟨res, by
       rw [mem_eigenSubmodule_iff]
       apply Subtype.ext
       have hω : deckDeRhamAlg ζ hζ ω.1.1 = ζ • ω.1.1 :=
         congrArg Subtype.val ((mem_eigenSubmodule_iff _ _ _ _ ω.1).mp ω.2)
       have hi : deckDeRhamAlg ζ hζ (interiorContraction (locSmooth D f hLoc).coordU ω.1.1) =
           interiorContraction (locSmooth D f hLoc).coordU ω.1.1 := by
         have h1 := interiorContraction_deckDeRhamAlg (locSmooth D f hLoc) ζ hζ ω.1.1
         rw [hω, ← algebraMap_smul (CubicExt (f h)) ζ, map_smul, algebraMap_smul] at h1
         have hζne : ζ ≠ 0 := by intro h0; subst h0; norm_num at hζ
         exact smul_right_injective _ hζne h1.symm
       change deckDeRhamAlg ζ hζ
         ((1 - 3 * (m : K))⁻¹ • (CubicExt.uElem • interiorContraction (locSmooth D f hLoc).coordU ω.1.1)) =
         ζ • ((1 - 3 * (m : K))⁻¹ • (CubicExt.uElem • interiorContraction (locSmooth D f hLoc).coordU ω.1.1))
       rw [map_smul, deckDeRhamAlg_smul, CubicExt.deckAut_uElem, hi, smul_assoc, smul_comm (1 - 3 * (m : K))⁻¹]⟩
  map_add' x y := Subtype.ext (Subtype.ext (by
    change (1 - 3 * (m : K))⁻¹ • (CubicExt.uElem •
        interiorContraction (locSmooth D f hLoc).coordU (x.1.1 + y.1.1)) =
      (1 - 3 * (m : K))⁻¹ • (CubicExt.uElem • interiorContraction (locSmooth D f hLoc).coordU x.1.1) +
      (1 - 3 * (m : K))⁻¹ • (CubicExt.uElem • interiorContraction (locSmooth D f hLoc).coordU y.1.1)
    rw [map_add, smul_add, smul_add]))
  map_smul' k x := Subtype.ext (Subtype.ext (by
    change (1 - 3 * (m : K))⁻¹ • (CubicExt.uElem • interiorContraction _ (k • x.1.1)) =
      k • ((1 - 3 * (m : K))⁻¹ • (CubicExt.uElem • interiorContraction _ x.1.1))
    rw [← algebraMap_smul (CubicExt (f h)) k x.1.1, map_smul, algebraMap_smul,
        smul_comm CubicExt.uElem k, smul_comm (1 - 3 * (m : K))⁻¹ k]))

/-- `poleHomotopyOp m p` preserves `poleFiltration k` for EVERY `k : ℕ`! -/
lemma poleHomotopyOp_mem_filtration (m k p : ℕ)
    {ω : eigenSubmodule (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ (Int.ofNat (p + 1))}
    (hω : ω ∈ poleFiltration f hLoc ζ hζ k (p + 1)) :
    poleHomotopyOp D f hLoc ζ hζ m p ω ∈ poleFiltration f hLoc ζ hζ k p := by
  obtain ⟨y, hy, heig, h1⟩ := hω
  have hiy_mem : interiorContraction D.coordU y ∈
      ⋀[CubicExt h]^p (KaehlerDifferential K (CubicExt h)) :=
    interiorContraction_mem_exteriorPower D.coordU hy
  have hiy_fix : deckDeRhamAlg ζ hζ (interiorContraction D.coordU y) =
      interiorContraction D.coordU y := by
    have h2 := interiorContraction_deckDeRhamAlg D ζ hζ y
    rw [heig, ← algebraMap_smul (CubicExt h) ζ, map_smul, algebraMap_smul] at h2
    have hζne : ζ ≠ 0 := by intro h0; subst h0; norm_num at hζ
    exact smul_right_injective _ hζne h2.symm
  refine ⟨(1 - 3 * (m : K))⁻¹ • (CubicExt.uElem (h := h) • interiorContraction D.coordU y), ?_, ?_, ?_⟩
  · rw [← algebraMap_smul (CubicExt h) (1 - 3 * (m : K))⁻¹]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hiy_mem)
  · rw [map_smul, deckDeRhamAlg_smul, CubicExt.deckAut_uElem, hiy_fix, smul_assoc,
        smul_comm (1 - 3 * (m : K))⁻¹]
  · change (1 - 3 * (m : K))⁻¹ • (CubicExt.uElem • interiorContraction (locSmooth D f hLoc).coordU ω.1.1) = _
    conv_rhs =>
      rw [map_smul, Algebra.smul_def (CubicExt.uElem (h := h)), map_mul,
          deRhamAlgMap_algebraMap, CubicExt.map_uElem, ← Algebra.smul_def]
    rw [h1, map_smul, loc_interiorContraction,
        smul_comm (CubicExt.uElem (h := f h)) ((hInvB f hLoc) ^ k),
        smul_comm (1 - 3 * (m : K))⁻¹ ((hInvB f hLoc) ^ k)]

/-- Core Lie-derivative identity on `CubicExt (f h)`:
`L_u((h⁻¹)^m) = 3m (h⁻¹)^{m+1} u²`, hence `u * L_u((h⁻¹)^m) = -3m (h⁻¹)^m`! -/
private lemma u_mul_lieDeriv_hInvB_pow (m : ℕ) :
    CubicExt.uElem (h := f h) • lieDeriv (locSmooth D f hLoc).coordU
        (algebraMap (CubicExt (f h)) _ ((hInvB f hLoc) ^ m)) =
      -(3 * (m : K)) • algebraMap (CubicExt (f h)) _ ((hInvB f hLoc) ^ m) := by
  rw [lieDeriv_apply, interiorContraction_algebraMap, map_zero, add_zero,
      deRhamTotalDiff_hInvB_pow f hLoc m, map_smul, interiorContraction_ι,
      (locSmooth D f hLoc).coordU_du, map_one, ← Algebra.algebraMap_eq_smul_one,
      Algebra.smul_def, ← map_mul, ← algebraMap_smul (CubicExt (f h)), Algebra.smul_def, ← map_mul]
  congr 1
  have hu3 : (CubicExt.uElem (h := f h)) ^ 3 = -(CubicExt.ofBase (K := K) (f h)) :=
    CubicExt.uElem_cube
  calc
    CubicExt.uElem * (3 * (m : CubicExt (f h)) * (hInvB f hLoc) ^ (m + 1) * CubicExt.uElem ^ 2)
      = 3 * (m : CubicExt (f h)) * (CubicExt.uElem ^ 3 * (hInvB f hLoc)) * (hInvB f hLoc) ^ m := by
        rw [pow_succ]; ring
    _ = 3 * (m : CubicExt (f h)) * (-(CubicExt.ofBase (K := K) (f h)) * hInvB f hLoc) *
          (hInvB f hLoc) ^ m := by rw [hu3]
    _ = -(3 * (m : CubicExt (f h))) * (hInvB f hLoc) ^ m := by
        rw [neg_mul, hB_mul_hInvB]; ring
    _ = algebraMap K (CubicExt (f h)) (-(3 * (m : K))) * (hInvB f hLoc) ^ m := by
        simp [map_neg, map_mul, map_ofNat, map_natCast]

/-- **THE MASTER POLE-ORDER HOMOTOPY IDENTITY (degree `p = 0`):**
For every `m ≥ 1` and `ω ∈ F_m Ω^0[ζ]`, `H_m(d ω) - ω ∈ F_{m - 1} Ω^0[ζ]`! -/
theorem poleFiltration_homotopy_zero (m : ℕ) (hm : 1 ≤ m)
    {ω : eigenSubmodule (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ 0}
    (hω : ω ∈ poleFiltration f hLoc ζ hζ m 0) :
    poleHomotopyOp D f hLoc ζ hζ m 0
        ((eigenComplex (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ).d 0 ω) - ω ∈
      poleFiltration f hLoc ζ hζ (m - 1) 0 := by
  obtain ⟨y, hy, heig, h1⟩ := hω
  obtain ⟨z, hz, hz_eq⟩ := u_mul_lieDeriv_sub_projKer_mem_h D ζ hζ 0 hy heig
  -- Project `z` to `ζ`-eigenspace
  have hz'_mem : deckProjAlg ζ hζ ζ z ∈ ⋀[CubicExt h]^0 (KaehlerDifferential K (CubicExt h)) := by
    change (3 : K)⁻¹ • (z + ζ ^ 2 • deckDeRhamAlg ζ hζ z +
      ζ • deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ z)) ∈ _
    have ha1 := deRhamAlgMap_mem_exteriorPower (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)).toAlgHom hz
    have ha2 := deRhamAlgMap_mem_exteriorPower (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)).toAlgHom ha1
    have hKs : ∀ (k : K) {t : DeRhamAlg K (CubicExt h)},
        t ∈ ⋀[CubicExt h]^0 (KaehlerDifferential K (CubicExt h)) →
        k • t ∈ ⋀[CubicExt h]^0 (KaehlerDifferential K (CubicExt h)) := fun k t ht => by
      rw [← algebraMap_smul (CubicExt h) k t]; exact Submodule.smul_mem _ _ ht
    exact hKs _ (Submodule.add_mem _ (Submodule.add_mem _ hz (hKs _ ha1)) (hKs _ ha2))
  have hz'_eq : CubicExt.uElem (h := h) • lieDeriv D.coordU y -
        projKer D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) y =
      CubicExt.ofBase (K := K) (h := h) h • deckProjAlg ζ hζ ζ z := by
    have hlhs_eig : deckDeRhamAlg ζ hζ
        (CubicExt.uElem (h := h) • lieDeriv D.coordU y -
          projKer D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) y) =
        ζ • (CubicExt.uElem (h := h) • lieDeriv D.coordU y -
          projKer D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) y) := by
      have hL_fix : deckDeRhamAlg ζ hζ (lieDeriv D.coordU y) = lieDeriv D.coordU y := by
        rw [lieDeriv_apply, map_add]
        have hζne : ζ ≠ 0 := by intro h0; subst h0; norm_num at hζ
        have hdy_eig : deckDeRhamAlg ζ hζ (deRhamTotalDiff K (CubicExt h) y) =
            ζ • deRhamTotalDiff K (CubicExt h) y := by
          change deRhamAlgMap (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom (deRhamTotalDiff K (CubicExt h) y) = _
          rw [deRhamAlgMap_totalDiff]
          change deRhamTotalDiff K (CubicExt h) (deckDeRhamAlg ζ hζ y) = _
          rw [heig, map_smul]
        have h1' := interiorContraction_deckDeRhamAlg D ζ hζ (deRhamTotalDiff K (CubicExt h) y)
        rw [hdy_eig, ← algebraMap_smul (CubicExt h) ζ (deRhamTotalDiff K (CubicExt h) y),
            map_smul, algebraMap_smul] at h1'
        have h2' := interiorContraction_deckDeRhamAlg D ζ hζ y
        rw [heig, ← algebraMap_smul (CubicExt h) ζ y, map_smul, algebraMap_smul] at h2'
        have h2'' : deckDeRhamAlg ζ hζ (interiorContraction D.coordU y) =
            interiorContraction D.coordU y := smul_right_injective _ hζne h2'.symm
        have h1'' : deckDeRhamAlg ζ hζ (interiorContraction D.coordU (deRhamTotalDiff K (CubicExt h) y)) =
            interiorContraction D.coordU (deRhamTotalDiff K (CubicExt h) y) :=
          smul_right_injective _ hζne h1'.symm
        have h3'' : deckDeRhamAlg ζ hζ (deRhamTotalDiff K (CubicExt h) (interiorContraction D.coordU y)) =
            deRhamTotalDiff K (CubicExt h) (interiorContraction D.coordU y) := by
          change deRhamAlgMap (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom
              (deRhamTotalDiff K (CubicExt h) (interiorContraction D.coordU y)) = _
          rw [deRhamAlgMap_totalDiff]
          change deRhamTotalDiff K (CubicExt h) (deckDeRhamAlg ζ hζ (interiorContraction D.coordU y)) = _
          rw [h2'']
        rw [h1'', h3'']
      have hp_smul : projKer D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) (ζ • y) =
          ζ • projKer D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) y := by
        rw [← algebraMap_smul (CubicExt h) ζ y, map_smul, algebraMap_smul]
      rw [map_sub, deckDeRhamAlg_smul, CubicExt.deckAut_uElem, hL_fix,
          ← projKer_deckDeRhamAlg D ζ hζ, heig, hp_smul, smul_assoc, smul_sub]
    have hproj := congrArg (deckProjAlg ζ hζ ζ) hz_eq
    rw [deckProjAlg_of_eq ζ hζ (zeta_cube hζ) hlhs_eig, deckProjAlg_smul_ofBase] at hproj
    exact hproj
  refine ⟨(1 - 3 * (m : K))⁻¹ • deckProjAlg ζ hζ ζ z, ?_, ?_, ?_⟩
  · rw [← algebraMap_smul (CubicExt h) (1 - 3 * (m : K))⁻¹]
    exact Submodule.smul_mem _ _ hz'_mem
  · rw [map_smul, deckProjAlg_eigen ζ hζ (zeta_cube hζ), smul_comm]
  · change (1 - 3 * (m : K))⁻¹ • (CubicExt.uElem •
        interiorContraction (locSmooth D f hLoc).coordU (deRhamTotalDiff K (CubicExt (f h)) ω.1.1)) -
      ω.1.1 = _
    have hi0 : interiorContraction (locSmooth D f hLoc).coordU ω.1.1 = 0 :=
      interiorContraction_mem_exteriorPower_zero _ ω.1.2
    have hLω : CubicExt.uElem (h := f h) •
        interiorContraction (locSmooth D f hLoc).coordU (deRhamTotalDiff K (CubicExt (f h)) ω.1.1) =
        CubicExt.uElem (h := f h) • lieDeriv (locSmooth D f hLoc).coordU ω.1.1 := by
      rw [lieDeriv_apply, hi0, map_zero, add_zero]
    rw [hLω]
    have hcalc : CubicExt.uElem (h := f h) • lieDeriv (locSmooth D f hLoc).coordU ω.1.1 =
        (1 - 3 * (m : K)) • ω.1.1 +
          (hInvB f hLoc) ^ (m - 1) • deRhamAlgMap (CubicExt.map f) (deckProjAlg ζ hζ ζ z) := by
      have hsplit_ω : projKer (locSmooth D f hLoc).coordU
          (KaehlerDifferential.D K (CubicExt (f h)) CubicExt.uElem) ω.1.1 = ω.1.1 := by
        have hs := projKer_add_wedge_contraction (locSmooth D f hLoc).coordU
          (KaehlerDifferential.D K (CubicExt (f h)) CubicExt.uElem) ω.1.1
        rwa [hi0, mul_zero, add_zero] at hs
      have hloc_z := congrArg (deRhamAlgMap (CubicExt.map f)) hz'_eq
      rw [map_sub, deRhamAlgMap_smul_abstract, CubicExt.map_uElem, ← loc_lieDeriv D f hLoc,
          ← loc_projKer D f hLoc, deRhamAlgMap_smul_abstract, CubicExt.map_ofBase] at hloc_z
      have hLmul := pole_lie_mul_abstract (locSmooth D f hLoc).coordU (CubicExt.uElem (h := f h))
        ((hInvB f hLoc) ^ m) (3 * (m : K)) ω.1.1 (deRhamAlgMap (CubicExt.map f) y) h1
        (u_mul_lieDeriv_hInvB_pow D f hLoc m)
      have hterm2 := pole_term2_abstract (CubicExt.ofBase (K := K) (f h)) (hInvB f hLoc)
        (hB_mul_hInvB f hLoc) m hm _ _ _ (eq_add_of_sub_eq' hloc_z)
      rw [← map_smul (projKer (locSmooth D f hLoc).coordU _), ← h1, hsplit_ω] at hterm2
      exact pole_combine_zero_abstract (3 * (m : K)) ω.1.1 _ _ _ hLmul hterm2
    rw [map_smul (deRhamAlgMap (CubicExt.map f))]
    exact pole_final_scale_abstract _ _ _ (1 - 3 * (m : K)) (one_sub_three_mul_ne_zero m)
      ((hInvB f hLoc) ^ (m - 1)) hcalc

/-- **THE MASTER POLE-ORDER HOMOTOPY IDENTITY (degree `p + 1`):**
For every `m ≥ 1`, `p : ℕ`, and `ω ∈ F_m Ω^{p+1}[ζ]`,
`d(H_m ω) + H_m(d ω) - ω ∈ F_{m - 1} Ω^{p+1}[ζ]`! -/
theorem poleFiltration_homotopy_succ (m : ℕ) (hm : 1 ≤ m) (p : ℕ)
    {ω : eigenSubmodule (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ (Int.ofNat (p + 1))}
    (hω : ω ∈ poleFiltration f hLoc ζ hζ m (p + 1)) :
    (show eigenSubmodule (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ (Int.ofNat (p + 1)) from
        (eigenComplex (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ).d (Int.ofNat p)
          (poleHomotopyOp D f hLoc ζ hζ m p ω)) +
      poleHomotopyOp D f hLoc ζ hζ m (p + 1)
        ((eigenComplex (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ).d (Int.ofNat (p + 1)) ω) -
      ω ∈ poleFiltration f hLoc ζ hζ (m - 1) (p + 1) := by
  obtain ⟨y, hy, heig, h1⟩ := hω
  obtain ⟨z, hz, hz_eq⟩ := u_mul_lieDeriv_sub_projKer_mem_h D ζ hζ (p + 1) hy heig
  have hz'_mem : deckProjAlg ζ hζ ζ z ∈ ⋀[CubicExt h]^(p + 1) (KaehlerDifferential K (CubicExt h)) := by
    change (3 : K)⁻¹ • (z + ζ ^ 2 • deckDeRhamAlg ζ hζ z +
      ζ • deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ z)) ∈ _
    have ha1 := deRhamAlgMap_mem_exteriorPower (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)).toAlgHom hz
    have ha2 := deRhamAlgMap_mem_exteriorPower (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)).toAlgHom ha1
    have hKs : ∀ (k : K) {t : DeRhamAlg K (CubicExt h)},
        t ∈ ⋀[CubicExt h]^(p + 1) (KaehlerDifferential K (CubicExt h)) →
        k • t ∈ ⋀[CubicExt h]^(p + 1) (KaehlerDifferential K (CubicExt h)) := fun k t ht => by
      rw [← algebraMap_smul (CubicExt h) k t]; exact Submodule.smul_mem _ _ ht
    exact hKs _ (Submodule.add_mem _ (Submodule.add_mem _ hz (hKs _ ha1)) (hKs _ ha2))
  have hz'_eq : CubicExt.uElem (h := h) • lieDeriv D.coordU y -
        projKer D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) y =
      CubicExt.ofBase (K := K) (h := h) h • deckProjAlg ζ hζ ζ z := by
    have hlhs_eig : deckDeRhamAlg ζ hζ
        (CubicExt.uElem (h := h) • lieDeriv D.coordU y -
          projKer D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) y) =
        ζ • (CubicExt.uElem (h := h) • lieDeriv D.coordU y -
          projKer D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) y) := by
      have hL_fix : deckDeRhamAlg ζ hζ (lieDeriv D.coordU y) = lieDeriv D.coordU y := by
        rw [lieDeriv_apply, map_add]
        have hζne : ζ ≠ 0 := by intro h0; subst h0; norm_num at hζ
        have hdy_eig : deckDeRhamAlg ζ hζ (deRhamTotalDiff K (CubicExt h) y) =
            ζ • deRhamTotalDiff K (CubicExt h) y := by
          change deRhamAlgMap (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom (deRhamTotalDiff K (CubicExt h) y) = _
          rw [deRhamAlgMap_totalDiff]
          change deRhamTotalDiff K (CubicExt h) (deckDeRhamAlg ζ hζ y) = _
          rw [heig, map_smul]
        have h1' := interiorContraction_deckDeRhamAlg D ζ hζ (deRhamTotalDiff K (CubicExt h) y)
        rw [hdy_eig, ← algebraMap_smul (CubicExt h) ζ (deRhamTotalDiff K (CubicExt h) y),
            map_smul, algebraMap_smul] at h1'
        have h2' := interiorContraction_deckDeRhamAlg D ζ hζ y
        rw [heig, ← algebraMap_smul (CubicExt h) ζ y, map_smul, algebraMap_smul] at h2'
        have h2'' : deckDeRhamAlg ζ hζ (interiorContraction D.coordU y) =
            interiorContraction D.coordU y := smul_right_injective _ hζne h2'.symm
        have h1'' : deckDeRhamAlg ζ hζ (interiorContraction D.coordU (deRhamTotalDiff K (CubicExt h) y)) =
            interiorContraction D.coordU (deRhamTotalDiff K (CubicExt h) y) :=
          smul_right_injective _ hζne h1'.symm
        have h3'' : deckDeRhamAlg ζ hζ (deRhamTotalDiff K (CubicExt h) (interiorContraction D.coordU y)) =
            deRhamTotalDiff K (CubicExt h) (interiorContraction D.coordU y) := by
          change deRhamAlgMap (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom
              (deRhamTotalDiff K (CubicExt h) (interiorContraction D.coordU y)) = _
          rw [deRhamAlgMap_totalDiff]
          change deRhamTotalDiff K (CubicExt h) (deckDeRhamAlg ζ hζ (interiorContraction D.coordU y)) = _
          rw [h2'']
        rw [h1'', h3'']
      have hp_smul : projKer D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) (ζ • y) =
          ζ • projKer D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) y := by
        rw [← algebraMap_smul (CubicExt h) ζ y, map_smul, algebraMap_smul]
      rw [map_sub, deckDeRhamAlg_smul, CubicExt.deckAut_uElem, hL_fix,
          ← projKer_deckDeRhamAlg D ζ hζ, heig, hp_smul, smul_assoc, smul_sub]
    have hproj := congrArg (deckProjAlg ζ hζ ζ) hz_eq
    rw [deckProjAlg_of_eq ζ hζ (zeta_cube hζ) hlhs_eig, deckProjAlg_smul_ofBase] at hproj
    exact hproj
  refine ⟨(1 - 3 * (m : K))⁻¹ • deckProjAlg ζ hζ ζ z, ?_, ?_, ?_⟩
  · rw [← algebraMap_smul (CubicExt h) (1 - 3 * (m : K))⁻¹]
    exact Submodule.smul_mem _ _ hz'_mem
  · rw [map_smul, deckProjAlg_eigen ζ hζ (zeta_cube hζ), smul_comm]
  · change deRhamTotalDiff K (CubicExt (f h))
        ((1 - 3 * (m : K))⁻¹ • (CubicExt.uElem • interiorContraction (locSmooth D f hLoc).coordU ω.1.1)) +
      (1 - 3 * (m : K))⁻¹ • (CubicExt.uElem •
        interiorContraction (locSmooth D f hLoc).coordU (deRhamTotalDiff K (CubicExt (f h)) ω.1.1)) -
      ω.1.1 = _
    let Bh := CubicExt (f h)
    let du := KaehlerDifferential.D K Bh CubicExt.uElem
    -- `d(u • ι_u ω) + u • ι_u(d ω) = du * ι_u(ω) + u • L_u(ω)`!
    have hcartan :
        deRhamTotalDiff K Bh (CubicExt.uElem (h := f h) • interiorContraction (locSmooth D f hLoc).coordU ω.1.1) +
          CubicExt.uElem (h := f h) • interiorContraction (locSmooth D f hLoc).coordU (deRhamTotalDiff K Bh ω.1.1) =
        ExteriorAlgebra.ι Bh du * interiorContraction (locSmooth D f hLoc).coordU ω.1.1 +
          CubicExt.uElem (h := f h) • lieDeriv (locSmooth D f hLoc).coordU ω.1.1 := by
      rw [Algebra.smul_def, deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap, AlgHom.commutes,
          ← Algebra.smul_def, lieDeriv_apply, smul_add]
      abel
    have hloc_z := congrArg (deRhamAlgMap (CubicExt.map f)) hz'_eq
    rw [map_sub, deRhamAlgMap_smul_abstract, CubicExt.map_uElem, ← loc_lieDeriv D f hLoc,
        ← loc_projKer D f hLoc, deRhamAlgMap_smul_abstract, CubicExt.map_ofBase] at hloc_z
    have hLmul := pole_lie_mul_abstract (locSmooth D f hLoc).coordU (CubicExt.uElem (h := f h))
      ((hInvB f hLoc) ^ m) (3 * (m : K)) ω.1.1 (deRhamAlgMap (CubicExt.map f) y) h1
      (u_mul_lieDeriv_hInvB_pow D f hLoc m)
    have hterm2 := pole_term2_abstract (CubicExt.ofBase (K := K) (f h)) (hInvB f hLoc)
      (hB_mul_hInvB f hLoc) m hm _ _ _ (eq_add_of_sub_eq' hloc_z)
    rw [← map_smul (projKer (locSmooth D f hLoc).coordU du), ← h1] at hterm2
    have hsum := pole_combine_succ_abstract (3 * (m : K)) ω.1.1 _ _ _ _ _
      (projKer_add_wedge_contraction (locSmooth D f hLoc).coordU du ω.1.1) hLmul hterm2
    rw [map_smul (deRhamTotalDiff K (CubicExt (f h))), ← smul_add, hcartan,
        map_smul (deRhamAlgMap (CubicExt.map f))]
    exact pole_final_scale_abstract _ _ _ (1 - 3 * (m : K)) (one_sub_three_mul_ne_zero m)
      ((hInvB f hLoc) ^ (m - 1)) hsum

/-- Degree-`p` object of the graded pole-order quotient `Gr_m Q^• = F_m / F_{m - 1}`. -/
abbrev gradedPoleSub (m p : ℕ) :
    Submodule K (poleFiltration f hLoc ζ hζ m p) :=
  (poleFiltration f hLoc ζ hζ (m - 1) p).comap (poleFiltration f hLoc ζ hζ m p).subtype

include D in
/-- Differential `d` on the graded pole-order quotient `Gr_m Q^• = F_m / F_{m - 1}` (`m ≥ 1`). -/
def gradedPoleDiff (m p : ℕ) :
    ((poleFiltration f hLoc ζ hζ m p) ⧸ gradedPoleSub f hLoc ζ hζ m p) →ₗ[K]
    ((poleFiltration f hLoc ζ hζ m (p + 1)) ⧸ gradedPoleSub f hLoc ζ hζ m (p + 1)) :=
  let dMap : poleFiltration f hLoc ζ hζ m p →ₗ[K] poleFiltration f hLoc ζ hζ m (p + 1) :=
    { toFun := fun x =>
        ⟨(eigenComplex (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ).d (Int.ofNat p) x.1,
          poleFiltration_diff D f hLoc ζ hζ m p x.2⟩
      map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun k x => Subtype.ext (map_smul _ k x.1) }
  Submodule.mapQ (gradedPoleSub f hLoc ζ hζ m p) (gradedPoleSub f hLoc ζ hζ m (p + 1)) dMap
    (fun _x hx' => poleFiltration_diff D f hLoc ζ hζ (m - 1) p hx')

include D in
/-- The graded pole-order quotient complex `Gr_m Q^• = F_m / F_{m - 1}` (`m ≥ 1`). -/
def gradedPoleComplex (m : ℕ) (_hm : 1 ≤ m) : KComplex.{u, u} K :=
  KComplex.ofNat
    (fun p => (poleFiltration f hLoc ζ hζ m p) ⧸ gradedPoleSub f hLoc ζ hζ m p)
    (fun p => gradedPoleDiff D f hLoc ζ hζ m p)
    (fun p => by
      refine LinearMap.ext fun q => ?_
      induction q using Submodule.Quotient.induction_on with | H x =>
      let y2 : poleFiltration f hLoc ζ hζ m (p + 2) :=
        ⟨(eigenComplex (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ).d (Int.ofNat (p + 1))
            ((eigenComplex (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ).d (Int.ofNat p) x.1),
          poleFiltration_diff D f hLoc ζ hζ m (p + 1) (poleFiltration_diff D f hLoc ζ hζ m p x.2)⟩
      change Submodule.Quotient.mk y2 = 0
      have hdd : y2.1 = 0 :=
        LinearMap.congr_fun
          ((eigenComplex (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ).d_comp_d (Int.ofNat p)) x.1
      rw [Submodule.Quotient.mk_eq_zero]
      change y2.1 ∈ poleFiltration f hLoc ζ hζ (m - 1) (p + 2)
      rw [hdd]; exact Submodule.zero_mem _)

include D in
/-- Induced contracting homotopy `H_pole` on `Gr_m Q^•` (`m ≥ 1`). -/
def gradedPoleHomotopy (m : ℕ) (_hm : 1 ≤ m) (p : ℕ) :
    ((poleFiltration f hLoc ζ hζ m (p + 1)) ⧸ gradedPoleSub f hLoc ζ hζ m (p + 1)) →ₗ[K]
    ((poleFiltration f hLoc ζ hζ m p) ⧸ gradedPoleSub f hLoc ζ hζ m p) :=
  let hMap : poleFiltration f hLoc ζ hζ m (p + 1) →ₗ[K] poleFiltration f hLoc ζ hζ m p :=
    { toFun := fun x =>
        ⟨poleHomotopyOp D f hLoc ζ hζ m p x.1,
          poleHomotopyOp_mem_filtration D f hLoc ζ hζ m m p x.2⟩
      map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun k x => Subtype.ext (map_smul _ k x.1) }
  Submodule.mapQ (gradedPoleSub f hLoc ζ hζ m (p + 1)) (gradedPoleSub f hLoc ζ hζ m p) hMap
    (fun _x hx' => poleHomotopyOp_mem_filtration D f hLoc ζ hζ m (m - 1) p hx')

include D in
/-- **Explicit Contracting Homotopy on `Gr_m Q^•` (`m ≥ 1`):**
`H_pole ∘ d = id` in degree `0`, and `d ∘ H_pole + H_pole ∘ d = id` in every degree `p + 1`! -/
theorem gradedPoleHomotopy_eq_id (m : ℕ) (hm : 1 ≤ m) :
    (gradedPoleHomotopy D f hLoc ζ hζ m hm 0).comp
        (gradedPoleDiff D f hLoc ζ hζ m 0) = LinearMap.id ∧
    ∀ p : ℕ,
      (gradedPoleDiff D f hLoc ζ hζ m p).comp
          (gradedPoleHomotopy D f hLoc ζ hζ m hm p) +
        (gradedPoleHomotopy D f hLoc ζ hζ m hm (p + 1)).comp
          (gradedPoleDiff D f hLoc ζ hζ m (p + 1)) = LinearMap.id := by
  constructor
  · refine LinearMap.ext fun q => ?_
    induction q using Submodule.Quotient.induction_on with | H x =>
    let lhs : poleFiltration f hLoc ζ hζ m 0 :=
      ⟨poleHomotopyOp D f hLoc ζ hζ m 0
          ((eigenComplex (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ).d 0 x.1),
        poleHomotopyOp_mem_filtration D f hLoc ζ hζ m m 0 (poleFiltration_diff D f hLoc ζ hζ m 0 x.2)⟩
    change Submodule.Quotient.mk lhs = Submodule.Quotient.mk x
    rw [Submodule.Quotient.eq]
    exact poleFiltration_homotopy_zero D f hLoc ζ hζ m hm x.2
  · intro p
    refine LinearMap.ext fun q => ?_
    induction q using Submodule.Quotient.induction_on with | H x =>
    let t1 : poleFiltration f hLoc ζ hζ m (p + 1) :=
      ⟨(eigenComplex (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ).d (Int.ofNat p)
          (poleHomotopyOp D f hLoc ζ hζ m p x.1),
        poleFiltration_diff D f hLoc ζ hζ m p (poleHomotopyOp_mem_filtration D f hLoc ζ hζ m m p x.2)⟩
    let t2 : poleFiltration f hLoc ζ hζ m (p + 1) :=
      ⟨poleHomotopyOp D f hLoc ζ hζ m (p + 1)
          ((eigenComplex (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ).d (Int.ofNat (p + 1)) x.1),
        poleHomotopyOp_mem_filtration D f hLoc ζ hζ m m (p + 1)
          (poleFiltration_diff D f hLoc ζ hζ m (p + 1) x.2)⟩
    change Submodule.Quotient.mk (p := gradedPoleSub f hLoc ζ hζ m (p + 1)) t1 +
        Submodule.Quotient.mk (p := gradedPoleSub f hLoc ζ hζ m (p + 1)) t2 =
      Submodule.Quotient.mk (p := gradedPoleSub f hLoc ζ hζ m (p + 1)) x
    rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
    exact poleFiltration_homotopy_succ D f hLoc ζ hζ m hm p x.2

include D hLoc in
/-- **Affine Cyclic-Cover Pole-Order Quasi-Isomorphism:**
For any smooth chart `D : SmoothCoordData K A h r` with `h` a non-zero-divisor in `A` and
localization `f : A →ₐ[K] Ah` inverting `h`, the restriction map on the `ζ`-eigenspace
`Ω•_{CubicExt h / K}[ζ] → Ω•_{CubicExt (f h) / K}[ζ]` is a **quasi-isomorphism**! -/
theorem affine_cyclic_pole_isQuasiIso
    (hreg : ∀ a : A, h * a = 0 → a = 0) :
    (eigenChainMap
      (ωC := deckDeRhamChain (K := K) (h := h) ζ hζ)
      (ωD := deckDeRhamChain (K := K) (h := f h) ζ hζ)
      (deRhamComplexMap (CubicExt.map (h := h) f))
      (by
        dsimp only [deckDeRhamChain]
        rw [← deRhamComplexMap_comp, ← deRhamComplexMap_comp]
        congr 1; apply AlgHom.ext; intro x; apply CubicExt.ext <;> simp [CubicExt.map, CubicExt.deckAut])
      ζ).IsQuasiIso := by
  let φ := eigenChainMap
    (ωC := deckDeRhamChain (K := K) (h := h) ζ hζ)
    (ωD := deckDeRhamChain (K := K) (h := f h) ζ hζ)
    (deRhamComplexMap (CubicExt.map (h := h) f))
    (by
      dsimp only [deckDeRhamChain]
      rw [← deRhamComplexMap_comp, ← deRhamComplexMap_comp]
      congr 1; apply AlgHom.ext; intro x; apply CubicExt.ext <;> simp [CubicExt.map, CubicExt.deckAut]) ζ
  let C₁ := eigenComplex (deRhamComplex K (CubicExt h)) (deckDeRhamChain ζ hζ) ζ
  let C₂ := eigenComplex (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ
  let E₁ (p : ℕ) := eigenSubmodule (deRhamComplex K (CubicExt h)) (deckDeRhamChain ζ hζ) ζ (Int.ofNat p)
  let E₂ (p : ℕ) := eigenSubmodule (deRhamComplex K (CubicExt (f h))) (deckDeRhamChain ζ hζ) ζ (Int.ofNat p)
  let d₁ (p : ℕ) : E₁ p →ₗ[K] E₁ (p + 1) := C₁.d (Int.ofNat p)
  let d₂ (p : ℕ) : E₂ p →ₗ[K] E₂ (p + 1) := C₂.d (Int.ofNat p)
  have hd₂_comp : ∀ (p : ℕ) (x : E₂ p), d₂ (p + 1) (d₂ p x) = 0 := fun p x =>
    LinearMap.congr_fun (C₂.d_comp_d (Int.ofNat p)) x
  have hinj_alg := deRhamAlgMap_cubicMap_injective D f hLoc hreg
  have hinj_φ : ∀ p : ℕ, Function.Injective (φ.f (Int.ofNat p)) := fun p x y hxy =>
    Subtype.ext (Subtype.ext (hinj_alg (congrArg (fun z => z.1.1) hxy)))
  have hF0_iff : ∀ (p : ℕ) (ω : E₂ p),
      ω ∈ poleFiltration f hLoc ζ hζ 0 p ↔ ∃ y : E₁ p, φ.f (Int.ofNat p) y = ω := by
    intro p ω
    constructor
    · rintro ⟨y, hy, heig, h1⟩
      let y' : (deRhamComplex K (CubicExt h)).obj (Int.ofNat p) := ⟨y, hy⟩
      refine ⟨⟨y', (mem_eigenSubmodule_iff (deRhamComplex K (CubicExt h))
          (deckDeRhamChain ζ hζ) ζ (Int.ofNat p) y').mpr (Subtype.ext heig)⟩,
        Subtype.ext (Subtype.ext ?_)⟩
      change deRhamAlgMap (CubicExt.map f) y = ω.1.1
      rw [h1, pow_zero, one_smul]
    · rintro ⟨y, rfl⟩
      refine ⟨y.1.1, y.1.2,
        congrArg Subtype.val ((mem_eigenSubmodule_iff _ _ _ _ y.1).mp y.2), ?_⟩
      rw [pow_zero, one_smul]; rfl
  -- Downward induction lemma 1a (`p = 0`): every `0`-cocycle in `F_m` already lies in `F_0`!
  have hred_cocycle_zero : ∀ (m : ℕ) (ω : E₂ 0),
      d₂ 0 ω = 0 → ω ∈ poleFiltration f hLoc ζ hζ m 0 →
      ω ∈ poleFiltration f hLoc ζ hζ 0 0 := by
    intro m
    induction m with
    | zero => intro ω _ hmem; exact hmem
    | succ k ih =>
      intro ω hω hmem
      have hdrop : poleHomotopyOp D f hLoc ζ hζ (k + 1) 0 (d₂ 0 ω) - ω ∈
          poleFiltration f hLoc ζ hζ k 0 :=
        poleFiltration_homotopy_zero D f hLoc ζ hζ (k + 1) (Nat.succ_pos k) hmem
      have hz : poleHomotopyOp D f hLoc ζ hζ (k + 1) 0 (d₂ 0 ω) = 0 := by
        rw [hω]; exact map_zero _
      rw [hz, zero_sub] at hdrop
      have hmemk : ω ∈ poleFiltration f hLoc ζ hζ k 0 := by
        simpa using Submodule.neg_mem _ hdrop
      exact ih ω hω hmemk
  -- Downward induction lemma 1b (`p = p' + 1`): every cocycle in `F_m` is cohomologous to one in `F_0`!
  have hred_cocycle_succ : ∀ (p' m : ℕ) (ω : E₂ (p' + 1)),
      d₂ (p' + 1) ω = 0 → ω ∈ poleFiltration f hLoc ζ hζ m (p' + 1) →
      ∃ ω₀ : E₂ (p' + 1), ω₀ ∈ poleFiltration f hLoc ζ hζ 0 (p' + 1) ∧
        d₂ (p' + 1) ω₀ = 0 ∧ ∃ η : E₂ p', ω - ω₀ = d₂ p' η := by
    intro p' m
    induction m with
    | zero =>
      intro ω hω hmem
      exact ⟨ω, hmem, hω, 0, by rw [sub_self, map_zero]⟩
    | succ k ih =>
      intro ω hω hmem
      let η₁ : E₂ p' := poleHomotopyOp D f hLoc ζ hζ (k + 1) p' ω
      have hdrop : d₂ p' η₁ + poleHomotopyOp D f hLoc ζ hζ (k + 1) (p' + 1) (d₂ (p' + 1) ω) - ω ∈
          poleFiltration f hLoc ζ hζ k (p' + 1) :=
        poleFiltration_homotopy_succ D f hLoc ζ hζ (k + 1) (Nat.succ_pos k) p' hmem
      have hz : poleHomotopyOp D f hLoc ζ hζ (k + 1) (p' + 1) (d₂ (p' + 1) ω) = 0 := by
        rw [hω]; exact map_zero _
      rw [hz, add_zero] at hdrop
      let ω₁ : E₂ (p' + 1) := ω - d₂ p' η₁
      have hω₁_mem : ω₁ ∈ poleFiltration f hLoc ζ hζ k (p' + 1) := by
        have : ω₁ = -(d₂ p' η₁ - ω) := by dsimp only [ω₁]; abel
        rw [this]; exact Submodule.neg_mem _ hdrop
      have hω₁_cyc : d₂ (p' + 1) ω₁ = 0 := by
        dsimp only [ω₁]; rw [map_sub, hω, hd₂_comp p' η₁, sub_self]
      obtain ⟨ω₀, hω₀_mem, hω₀_cyc, η₂, hdiff⟩ := ih ω₁ hω₁_cyc hω₁_mem
      refine ⟨ω₀, hω₀_mem, hω₀_cyc, η₁ + η₂, ?_⟩
      rw [map_add]
      have : ω - ω₀ = (ω - ω₁) + (ω₁ - ω₀) := by abel
      rw [this, hdiff]; dsimp only [ω₁]; abel
  -- Key downward induction lemma 2 (for injectivity): if `η ∈ F_m` has `d η ∈ F_0`, then `∃ η₀ ∈ F_0, d η₀ = d η`!
  have hred_coboundary : ∀ (p' m : ℕ) (η : E₂ p'),
      η ∈ poleFiltration f hLoc ζ hζ m p' →
      d₂ p' η ∈ poleFiltration f hLoc ζ hζ 0 (p' + 1) →
      ∃ η₀ : E₂ p', η₀ ∈ poleFiltration f hLoc ζ hζ 0 p' ∧
        d₂ p' η₀ = d₂ p' η := by
    intro p' m
    induction m with
    | zero => intro η hη _; exact ⟨η, hη, rfl⟩
    | succ k ih =>
      intro η hη hdη
      have hdηk : d₂ p' η ∈ poleFiltration f hLoc ζ hζ k (p' + 1) :=
        poleFiltration_le_of_le f hLoc ζ hζ (Nat.zero_le k) (p' + 1) hdη
      have hH_dη : poleHomotopyOp D f hLoc ζ hζ (k + 1) p' (d₂ p' η) ∈
          poleFiltration f hLoc ζ hζ k p' :=
        poleHomotopyOp_mem_filtration D f hLoc ζ hζ (k + 1) k p' hdηk
      cases p' with
      | zero =>
        have hdrop : poleHomotopyOp D f hLoc ζ hζ (k + 1) 0 (d₂ 0 η) - η ∈
            poleFiltration f hLoc ζ hζ k 0 :=
          poleFiltration_homotopy_zero D f hLoc ζ hζ (k + 1) (Nat.succ_pos k) hη
        have hηk : η ∈ poleFiltration f hLoc ζ hζ k 0 := by
          have : η = poleHomotopyOp D f hLoc ζ hζ (k + 1) 0 (d₂ 0 η) -
              (poleHomotopyOp D f hLoc ζ hζ (k + 1) 0 (d₂ 0 η) - η) := by abel
          rw [this]; exact Submodule.sub_mem _ hH_dη hdrop
        exact ih η hηk hdη
      | succ p'' =>
        have hdrop : d₂ p'' (poleHomotopyOp D f hLoc ζ hζ (k + 1) p'' η) +
              poleHomotopyOp D f hLoc ζ hζ (k + 1) (p'' + 1) (d₂ (p'' + 1) η) - η ∈
            poleFiltration f hLoc ζ hζ k (p'' + 1) :=
          poleFiltration_homotopy_succ D f hLoc ζ hζ (k + 1) (Nat.succ_pos k) p'' hη
        let η' : E₂ (p'' + 1) := η - d₂ p'' (poleHomotopyOp D f hLoc ζ hζ (k + 1) p'' η)
        have hη'k : η' ∈ poleFiltration f hLoc ζ hζ k (p'' + 1) := by
          have : η' = poleHomotopyOp D f hLoc ζ hζ (k + 1) (p'' + 1) (d₂ (p'' + 1) η) -
              (d₂ p'' (poleHomotopyOp D f hLoc ζ hζ (k + 1) p'' η) +
                poleHomotopyOp D f hLoc ζ hζ (k + 1) (p'' + 1) (d₂ (p'' + 1) η) - η) := by
            dsimp only [η']; abel
          rw [this]; exact Submodule.sub_mem _ hH_dη hdrop
        have hdη' : d₂ (p'' + 1) η' = d₂ (p'' + 1) η := by
          dsimp only [η']
          rw [map_sub, hd₂_comp p'' _, sub_zero]
        obtain ⟨η₀, hη₀_mem, hη₀_d⟩ := ih η' hη'k (by rw [hdη']; exact hdη)
        exact ⟨η₀, hη₀_mem, hη₀_d.trans hdη'⟩
  -- Now prove bijectivity of `φ.mapH n` for all `n : ℤ`!
  intro n
  cases n with
  | negSucc k =>
    have h1 : Subsingleton (C₁.H (Int.negSucc k)) := ⟨fun x y => by
      induction x using Submodule.Quotient.induction_on with | H x =>
      induction y using Submodule.Quotient.induction_on with | H y =>
      have : x = y := Subtype.ext (Subtype.ext rfl); rw [this]⟩
    have h2 : Subsingleton (C₂.H (Int.negSucc k)) := ⟨fun x y => by
      induction x using Submodule.Quotient.induction_on with | H x =>
      induction y using Submodule.Quotient.induction_on with | H y =>
      have : x = y := Subtype.ext (Subtype.ext rfl); rw [this]⟩
    exact ⟨fun _ _ _ => h1.elim _ _, fun _ => ⟨0, h2.elim _ _⟩⟩
  | ofNat p =>
    refine ⟨?_, ?_⟩
    · -- Injectivity on `H^p`:
      rw [injective_iff_map_eq_zero]
      intro c hc
      induction c using Submodule.Quotient.induction_on with | H c =>
      rcases c with ⟨a, ha⟩
      have hda : C₁.d (Int.ofNat p) a = 0 := ha
      change φ.mapH (Int.ofNat p) (C₁.mkH (Int.ofNat p) a hda) = 0 at hc
      rw [KChainMap.mapH_mkH, KComplex.mkH_eq_zero_iff] at hc
      change C₁.mkH (Int.ofNat p) a hda = 0
      rw [KComplex.mkH_eq_zero_iff]
      cases p with
      | zero =>
        obtain ⟨y, hy⟩ := hc
        have hφa : φ.f 0 a = 0 := by
          have : C₂.dEq (sub_add_cancel (0 : ℤ) 1) y = 0 := by
            have : y = 0 := Subtype.ext rfl
            rw [this, map_zero]
          exact hy.symm.trans this
        have ha0 : a = 0 := hinj_φ 0 (hφa.trans (map_zero _).symm)
        refine ⟨0, by rw [map_zero, ha0]⟩
      | succ p' =>
        have hc' : φ.f (Int.ofNat (p' + 1)) a ∈ C₂.boundaries (Int.ofNat p' + 1) := hc
        rw [KComplex.mem_boundaries_succ_iff] at hc'
        obtain ⟨η, hη⟩ := hc'
        obtain ⟨m, hηm⟩ := poleFiltration_exhaust D f hLoc ζ hζ p' η
        have hdη0 : d₂ p' η ∈ poleFiltration f hLoc ζ hζ 0 (p' + 1) := by
          have hη' : d₂ p' η = φ.f (Int.ofNat (p' + 1)) a := hη
          rw [hη']
          exact (hF0_iff (p' + 1) (φ.f (Int.ofNat (p' + 1)) a)).mpr ⟨a, rfl⟩
        obtain ⟨η₀, hη₀_mem, hη₀_d⟩ := hred_coboundary p' m η hηm hdη0
        obtain ⟨α, hα⟩ := (hF0_iff p' η₀).mp hη₀_mem
        let α' : C₁.obj (Int.ofNat p') := α
        refine (KComplex.mem_boundaries_succ_iff C₁ p' a).mpr ⟨α', hinj_φ (p' + 1) ?_⟩
        have hcomm : φ.f (Int.ofNat (p' + 1)) (C₁.d (Int.ofNat p') α') = d₂ p' (φ.f (Int.ofNat p') α') :=
          (φ.comm_apply (Int.ofNat p') α').symm
        change φ.f (Int.ofNat (p' + 1)) (C₁.d (Int.ofNat p') α') = φ.f (Int.ofNat (p' + 1)) a
        rw [hcomm, show φ.f (Int.ofNat p') α' = η₀ from hα, hη₀_d]
        exact hη
    · -- Surjectivity on `H^p`:
      intro c
      induction c using Submodule.Quotient.induction_on with | H c =>
      rcases c with ⟨ω, hω⟩
      obtain ⟨m, hωm⟩ := poleFiltration_exhaust D f hLoc ζ hζ p ω
      cases p with
      | zero =>
        have hω0 : ω ∈ poleFiltration f hLoc ζ hζ 0 0 := hred_cocycle_zero m ω hω hωm
        obtain ⟨a, ha⟩ := (hF0_iff 0 ω).mp hω0
        let a' : C₁.obj (Int.ofNat 0) := a
        have hda : C₁.d (Int.ofNat 0) a' = 0 := by
          apply hinj_φ 1
          have hcomm : φ.f (Int.ofNat 1) (C₁.d (Int.ofNat 0) a') = d₂ 0 (φ.f (Int.ofNat 0) a') :=
            (φ.comm_apply (Int.ofNat 0) a').symm
          rw [hcomm, show φ.f (Int.ofNat 0) a' = ω from ha, show d₂ 0 ω = 0 from hω, map_zero]
          rfl
        refine ⟨C₁.mkH (Int.ofNat 0) a' hda, ?_⟩
        change φ.mapH (Int.ofNat 0) (C₁.mkH (Int.ofNat 0) a' hda) = Submodule.Quotient.mk ⟨ω, hω⟩
        rw [KChainMap.mapH_mkH]
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        rw [Submodule.Quotient.eq]
        change φ.f (Int.ofNat 0) a' - ω ∈ C₂.boundaries (Int.ofNat 0)
        rw [show φ.f (Int.ofNat 0) a' = ω from ha, sub_self]; exact Submodule.zero_mem _
      | succ p' =>
        obtain ⟨ω₀, hω₀_mem, hω₀_cyc, η, hdiff⟩ := hred_cocycle_succ p' m ω hω hωm
        obtain ⟨a, ha⟩ := (hF0_iff (p' + 1) ω₀).mp hω₀_mem
        let a' : C₁.obj (Int.ofNat (p' + 1)) := a
        have hda : C₁.d (Int.ofNat (p' + 1)) a' = 0 := by
          apply hinj_φ (p' + 2)
          have hcomm : φ.f (Int.ofNat (p' + 2)) (C₁.d (Int.ofNat (p' + 1)) a') =
              d₂ (p' + 1) (φ.f (Int.ofNat (p' + 1)) a') :=
            (φ.comm_apply (Int.ofNat (p' + 1)) a').symm
          rw [hcomm, show φ.f (Int.ofNat (p' + 1)) a' = ω₀ from ha, hω₀_cyc, map_zero]
          rfl
        refine ⟨C₁.mkH (Int.ofNat (p' + 1)) a' hda, ?_⟩
        change φ.mapH (Int.ofNat (p' + 1)) (C₁.mkH (Int.ofNat (p' + 1)) a' hda) =
          Submodule.Quotient.mk ⟨ω, hω⟩
        rw [KChainMap.mapH_mkH]
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        rw [Submodule.Quotient.eq]
        change φ.f (Int.ofNat (p' + 1)) a' - ω ∈ C₂.boundaries (Int.ofNat p' + 1)
        rw [show φ.f (Int.ofNat (p' + 1)) a' = ω₀ from ha, KComplex.mem_boundaries_succ_iff]
        refine ⟨-η, ?_⟩
        let ω' : E₂ (p' + 1) := ω
        have hdiff' : ω' - ω₀ = d₂ p' η := hdiff
        change d₂ p' (-η) = ω₀ - ω'
        rw [map_neg, ← hdiff', neg_sub]

end AffinePoleOrder

end AffinePoleOrderWrapper

end FptCyclicHomotopy

end

universe u

theorem solution : FptCyclicHomotopy.AffinePoleQIProp.{u} where
  affine_cyclic_pole_isQuasiIso := @FptCyclicHomotopy.affine_cyclic_pole_isQuasiIso.{u}
