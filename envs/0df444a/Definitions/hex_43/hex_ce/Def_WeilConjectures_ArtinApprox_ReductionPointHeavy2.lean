-- Prove2me | Definitions.hex_43.hex_ce.Def_WeilConjectures_ArtinApprox_ReductionPointHeavy2
-- name    : WeilConjectures_ArtinApprox_ReductionPointHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:29:20.653656+00:00
-- url     : https://prove2.me/theorems/43cebad2-7b52-56c0-a941-4f3510e92c44
-- title:
--   Maps between $L^h$ and $K_1\langle x\rangle$
-- statement:
--   With $K_1/K$ étale, the file introduces: `psiLoc`: $K[x]_{\mathfrak m}\to K_1\langle x\rangle$ and `algebraLocA`; `liftLocA`: $L^h\to K_1\langle x\rangle$; `sigma0`, `sigmaK`: the residue isomorphism $K_1\to L^h/\mathfrak m$ as a ring map and as a $K$-algebra map; `sec`: the $K$-algebra section $K_1\to L^h$ lifting it (étaleness); `phiK₁`: $K_1[x]\to L^h$, $x_i\mapsto x_i-\sec(\theta(x_i))$, with `algebraPolyLh`; and `gA`: $K_1\langle x\rangle\to L^h$.
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Section 6, the case of a ground field, p. 51 (Numdam PDF p. 30). Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 153.7 (tag 04GK), p. 415. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ce.hex_79.Def_WeilConjectures_ArtinApprox_AlgPSHeavy4
import Definitions.hex_b7.hex_a5.Def_WeilConjectures_ArtinApprox_AlgPSUnivHeavy3
import Definitions.hex_8f.hex_89.Def_WeilConjectures_ArtinApprox_ReductionPointHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Maps between $L^h$ and $K_1\langle x\rangle$ -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open IsLocalRing MvPolynomial
open WeilConjectures.Etale.Henselization

namespace WeilConjectures.ArtinApprox

universe u

section Point

variable {K : Type u} [Field K] {n : ℕ} (𝔪 : Ideal (MvPolynomial (Fin n) K)) [𝔪.IsMaximal]
variable {K₁ : Type u} [Field K₁] [Algebra K K₁]
variable (θ : MvPolynomial (Fin n) K →ₐ[K] K₁)

local notation "Loc" => Localization.AtPrime 𝔪

local notation "Lh" => pairHenselization (maximalIdeal (Localization.AtPrime 𝔪))

local notation "A₁" => AlgPS K₁ n

omit [𝔪.IsMaximal] in

theorem psi0_sub_mem (p : MvPolynomial (Fin n) K) :
    psi0 θ p - algebraMap K₁ A₁ (θ p) ∈ maximalIdeal A₁ := by
  rw [maximalIdeal_algPS]
  have h : shiftHom θ p - C (θ p) ∈ idealOfVars (Fin n) K₁ := by
    rw [mem_idealOfVars_iff, map_sub, constantCoeff_shiftHom, constantCoeff_C, sub_self]
  have := Ideal.mem_map_of_mem (algebraMap (MvPolynomial (Fin n) K₁) A₁) h
  rwa [map_sub] at this

variable {𝔪} (hker : RingHom.ker θ = 𝔪)

include hker in
theorem isUnit_psi0 (s : 𝔪.primeCompl) : IsUnit (psi0 θ (s : MvPolynomial (Fin n) K)) := by
  by_contra h
  have hm : psi0 θ (s : MvPolynomial (Fin n) K) ∈ maximalIdeal A₁ := (mem_maximalIdeal _).mpr h
  have h2 := sub_mem hm (psi0_sub_mem θ s)
  rw [sub_sub_cancel] at h2
  have hθ : θ s ≠ 0 := fun h0 ↦ s.2 (by
    have : (s : MvPolynomial (Fin n) K) ∈ RingHom.ker θ := RingHom.mem_ker.mpr h0
    rwa [hker] at this)
  exact (mem_maximalIdeal _).mp h2 ((isUnit_iff_ne_zero.mpr hθ).map _)

/-- The map `K[x]_𝔪 → K₁⟨x⟩`. -/
def psiLoc : Loc →+* A₁ :=
  IsLocalization.lift (M := 𝔪.primeCompl) (S := Loc) (isUnit_psi0 θ hker)

theorem psiLoc_algebraMap (p : MvPolynomial (Fin n) K) :
    psiLoc θ hker (algebraMap _ Loc p) = psi0 θ p :=
  IsLocalization.lift_eq _ _

/-- The `K[x]_𝔪`-algebra structure on `K₁⟨x⟩`. -/
abbrev algebraLocA : Algebra Loc A₁ := (psiLoc θ hker).toAlgebra

theorem map_maximalIdeal_le_A :
    letI := algebraLocA θ hker
    (maximalIdeal Loc).map (algebraMap Loc A₁) ≤ maximalIdeal A₁ := by
  let := algebraLocA θ hker
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, Ideal.map_le_iff_le_comap]
  intro p hp
  rw [Ideal.mem_comap, RingHom.comp_apply]
  change psiLoc θ hker _ ∈ _
  rw [psiLoc_algebraMap]
  have := psi0_sub_mem θ p
  rwa [show θ p = 0 from RingHom.mem_ker.mp (hker ▸ hp), map_zero, sub_zero] at this

/-- The map `L^h → K₁⟨x⟩`. -/
def liftLocA : Lh →+* A₁ :=
  letI := algebraLocA θ hker
  (pairHenselizationLift (map_maximalIdeal_le_A θ hker) : Lh →ₐ[Loc] A₁)

theorem liftLocA_algebraMap (l : Loc) : liftLocA θ hker (algebraMap Loc Lh l) = psiLoc θ hker l := by
  let := algebraLocA θ hker
  exact (pairHenselizationLift (map_maximalIdeal_le_A θ hker)).commutes l

theorem liftLocA_mem {z : Lh} (hz : z ∈ maximalIdeal Lh) : liftLocA θ hker z ∈ maximalIdeal A₁ := by
  rw [maximalIdeal_pairHenselization] at hz
  have hle : (maximalIdeal Loc).map (algebraMap Loc Lh) ≤ (maximalIdeal A₁).comap (liftLocA θ hker) := by
    rw [Ideal.map_le_iff_le_comap]
    intro l hl
    rw [Ideal.mem_comap, Ideal.mem_comap, liftLocA_algebraMap]
    let := algebraLocA θ hker
    exact map_maximalIdeal_le_A θ hker (Ideal.mem_map_of_mem (algebraMap Loc A₁) hl)
  exact hle hz

include hker in
theorem rho0_ker (p : MvPolynomial (Fin n) K) (hp : p ∈ RingHom.ker θ) : rho0 𝔪 p = 0 := by
  rw [hker] at hp
  rw [rho0, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, maximalIdeal_pairHenselization]
  refine Ideal.mem_map_of_mem _ ?_
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  exact Ideal.mem_map_of_mem _ hp

variable (hθ : Function.Surjective θ)

/-- The residue map `K₁ → L^h ⧸ 𝔪`. -/
def sigma0 : K₁ →+* Lh ⧸ maximalIdeal Lh :=
  (Ideal.Quotient.lift (RingHom.ker θ) (rho0 𝔪) (rho0_ker θ hker)).comp
    (Ideal.quotientKerAlgEquivOfSurjective hθ).symm.toAlgHom.toRingHom

theorem sigma0_apply (p : MvPolynomial (Fin n) K) : sigma0 θ hker hθ (θ p) = rho0 𝔪 p := by
  have : (Ideal.quotientKerAlgEquivOfSurjective hθ).symm (θ p) = Ideal.Quotient.mk _ p := by
    apply (Ideal.quotientKerAlgEquivOfSurjective hθ).injective
    rw [AlgEquiv.apply_symm_apply]
    rfl
  change Ideal.Quotient.lift _ (rho0 𝔪) (rho0_ker θ hker)
    ((Ideal.quotientKerAlgEquivOfSurjective hθ).symm (θ p)) = _
  rw [this, Ideal.Quotient.lift_mk]

/-- The residue map `K₁ → L^h ⧸ 𝔪` as a `K`-algebra map. -/
def sigmaK : letI := algebraKLh 𝔪; K₁ →ₐ[K] Lh ⧸ maximalIdeal Lh :=
  letI := algebraKLh 𝔪
  { sigma0 θ hker hθ with
    commutes' := fun a ↦ by
      change sigma0 θ hker hθ (algebraMap K K₁ a) = _
      rw [← θ.commutes, sigma0_apply, rho0, RingHom.comp_apply, RingHom.comp_apply,
        ← IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K) Loc]
      rfl }

variable [Algebra.Etale K K₁]

/-- The `K`-algebra section `K₁ → L^h` lifting the residue map. -/
def sec : letI := algebraKLh 𝔪; K₁ →ₐ[K] Lh :=
  letI := algebraKLh 𝔪
  (existsUnique_algHom_lift_of_etale (sigmaK θ hker hθ)).exists.choose

theorem sec_spec :
    letI := algebraKLh 𝔪
    (Ideal.Quotient.mkₐ K (maximalIdeal Lh)).comp (sec θ hker hθ) = sigmaK θ hker hθ := by
  let := algebraKLh 𝔪
  exact (existsUnique_algHom_lift_of_etale (sigmaK θ hker hθ)).exists.choose_spec

theorem sec_sub_mem (p : MvPolynomial (Fin n) K) :
    sec θ hker hθ (θ p) - algebraMap Loc Lh (algebraMap _ Loc p) ∈ maximalIdeal Lh := by
  let := algebraKLh 𝔪
  have h := congrArg (fun f ↦ f (θ p)) (sec_spec θ hker hθ)
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h
  change _ = sigma0 θ hker hθ (θ p) at h
  rw [sigma0_apply] at h
  exact Ideal.Quotient.eq.mp h

theorem sec_algebraMap (a : K) :
    sec θ hker hθ (algebraMap K K₁ a) =
      algebraMap Loc Lh (algebraMap (MvPolynomial (Fin n) K) Loc (C a)) := by
  let := algebraKLh 𝔪
  rw [AlgHom.commutes]
  change algebraMap Loc Lh (algebraMap K Loc a) = _
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K) Loc]
  rfl

/-- The map `K₁[x] → L^h`, `x_i ↦ x_i − sec(θ(x_i))`. -/
def phiK₁ : MvPolynomial (Fin n) K₁ →+* Lh :=
  letI := algebraKLh 𝔪
  eval₂Hom (sec θ hker hθ : K₁ →+* Lh) fun i : Fin n ↦
    algebraMap Loc Lh (algebraMap (MvPolynomial (Fin n) K) Loc (X i)) - sec θ hker hθ (θ (X i))

/-- The `K₁[x]`-algebra structure on `L^h`. -/
abbrev algebraPolyLh : Algebra (MvPolynomial (Fin n) K₁) Lh := (phiK₁ θ hker hθ).toAlgebra

theorem map_idealOfVars_le_Lh :
    letI := algebraPolyLh θ hker hθ
    (idealOfVars (Fin n) K₁).map (algebraMap (MvPolynomial (Fin n) K₁) Lh) ≤ maximalIdeal Lh := by
  let := algebraPolyLh θ hker hθ
  rw [Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  change phiK₁ θ hker hθ (X i) ∈ maximalIdeal Lh
  rw [phiK₁, eval₂Hom_X', ← neg_sub]
  exact neg_mem (sec_sub_mem θ hker hθ (X i))

/-- The map `K₁⟨x⟩ → L^h`. -/
def gA : A₁ →+* Lh :=
  letI := algebraPolyLh θ hker hθ
  (AlgPS.lift (map_idealOfVars_le_Lh θ hker hθ) : A₁ →ₐ[MvPolynomial (Fin n) K₁] Lh)

theorem gA_algebraMap (q : MvPolynomial (Fin n) K₁) :
    gA θ hker hθ (algebraMap _ A₁ q) = phiK₁ θ hker hθ q := by
  let := algebraPolyLh θ hker hθ
  exact (AlgPS.lift (map_idealOfVars_le_Lh θ hker hθ)).commutes q

theorem gA_comp_psiLoc : (gA θ hker hθ).comp (psiLoc θ hker) = algebraMap Loc Lh := by
  refine IsLocalization.ringHom_ext 𝔪.primeCompl ?_
  rw [RingHom.comp_assoc, psiLoc, IsLocalization.lift_comp]
  refine MvPolynomial.ringHom_ext (fun a ↦ ?_) (fun i ↦ ?_)
  · simp only [psi0, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, gA_algebraMap,
      shiftHom, aeval_C, MvPolynomial.algebraMap_apply]
    rw [phiK₁, eval₂Hom_C, RingHom.coe_coe, sec_algebraMap]
  · simp only [psi0, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, gA_algebraMap,
      shiftHom, aeval_X, map_add, phiK₁, eval₂Hom_X', eval₂Hom_C]
    ring

theorem liftLocA_sec (t : K₁) : liftLocA θ hker (sec θ hker hθ t) = algebraMap K₁ A₁ t := by
  let _ : Algebra K Lh := algebraKLh 𝔪
  let _ : Algebra K A₁ := ((algebraMap K₁ A₁).comp (algebraMap K K₁)).toAlgebra
  let τ₁ : K₁ →ₐ[K] A₁ :=
    { (liftLocA θ hker).comp (sec θ hker hθ : K₁ →+* Lh) with
      commutes' := fun a ↦ by
        change liftLocA θ hker (sec θ hker hθ (algebraMap K K₁ a)) = _
        rw [sec_algebraMap, liftLocA_algebraMap, psiLoc_algebraMap]
        simp only [psi0, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, shiftHom,
          aeval_C, MvPolynomial.algebraMap_apply]
        rfl }
  let τ₂ : K₁ →ₐ[K] A₁ := { algebraMap K₁ A₁ with commutes' := fun _ ↦ rfl }
  have h1 : (Ideal.Quotient.mkₐ K (maximalIdeal A₁)).comp τ₁ =
      (Ideal.Quotient.mkₐ K (maximalIdeal A₁)).comp τ₂ := by
    refine AlgHom.ext fun t ↦ ?_
    obtain ⟨p, rfl⟩ := hθ t
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    refine Ideal.Quotient.eq.mpr ?_
    change liftLocA θ hker (sec θ hker hθ (θ p)) - algebraMap K₁ A₁ (θ p) ∈ _
    have ha := liftLocA_mem θ hker (sec_sub_mem θ hker hθ p)
    rw [map_sub, liftLocA_algebraMap, psiLoc_algebraMap] at ha
    have := add_mem ha (psi0_sub_mem θ p)
    rwa [sub_add_sub_cancel] at this
  have h2 := (existsUnique_algHom_lift_of_etale
    ((Ideal.Quotient.mkₐ K (maximalIdeal A₁)).comp τ₂)).unique h1 rfl
  exact AlgHom.congr_fun h2 t

end Point

end WeilConjectures.ArtinApprox


