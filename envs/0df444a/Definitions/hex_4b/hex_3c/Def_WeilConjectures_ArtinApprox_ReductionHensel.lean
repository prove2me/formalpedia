-- Prove2me | Definitions.hex_4b.hex_3c.Def_WeilConjectures_ArtinApprox_ReductionHensel
-- name    : WeilConjectures_ArtinApprox_ReductionHensel
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:21:41.393966+00:00
-- url     : https://prove2.me/theorems/4b3c6861-5003-50ef-adf1-7455fe77b427
-- title:
--   Henselization of a quotient: the comparison maps
-- statement:
--   For a surjective map $\pi:L\to B$ of local rings with henselizations $L^h$, $B^h$, the file introduces `kerMapH π` $=(\ker\pi)L^h$, `quotToQ`: $B\to L^h/(\ker\pi)L^h$, and the algebra structures `algebraQ` ($B$-algebra) and `algebraLBh` ($L$-algebra on $B^h$). It proves that quotients of henselian local rings by proper ideals are henselian local and that $\pi$ is compatible with the maximal ideals.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 156.2 (tag 05WQ), p. 426. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4f.hex_76.Def_WeilConjectures_ArtinApprox_AlgPSUniv
import Definitions.hex_e7.hex_f0.Def_WeilConjectures_ArtinApprox_ReductionCauchy
import Definitions.hex_1c.hex_20.Def_WeilConjectures_Etale_HenselNoethPair

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Henselization of a quotient: the comparison maps -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open IsLocalRing
open WeilConjectures.Etale.Henselization

namespace WeilConjectures.ArtinApprox

universe u

section Quot

variable {R : Type*} [CommRing R] [IsLocalRing R]

theorem mk_mem_maximalIdeal_quotient_iff (J : Ideal R) [IsLocalRing (R ⧸ J)] (x : R) :
    Ideal.Quotient.mk J x ∈ maximalIdeal (R ⧸ J) ↔ x ∈ maximalIdeal R := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hx
    have hu : IsUnit x := by rwa [mem_maximalIdeal, mem_nonunits_iff, not_not] at hx
    exact (mem_maximalIdeal _).mp h (hu.map _)
  · rw [maximalIdeal_quotient]
    exact Ideal.mem_map_of_mem _ h

omit [IsLocalRing R] in

theorem henselianLocalRing_quotient [HenselianLocalRing R] (J : Ideal R) (hJ : J ≠ ⊤) :
    HenselianLocalRing (R ⧸ J) := by
  have : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  have : IsLocalRing (R ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have hunit : ∀ x : R, IsUnit (Ideal.Quotient.mk J x) → IsUnit x := fun x hx ↦ by
    by_contra h
    have : x ∈ maximalIdeal R := (mem_maximalIdeal _).mpr h
    rw [← mk_mem_maximalIdeal_quotient_iff J] at this
    exact (mem_maximalIdeal _).mp this hx
  refine { is_henselian := fun f hf a₀ h₁ h₂ ↦ ?_ }
  obtain ⟨g, hgf, -, hg⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts f).mpr (Polynomial.map_surjective _ Ideal.Quotient.mk_surjective f)) hf
  obtain ⟨b₀, rfl⟩ := Ideal.Quotient.mk_surjective a₀
  have hev : ∀ (p : Polynomial R) (b : R),
      (p.map (Ideal.Quotient.mk J)).eval (Ideal.Quotient.mk J b) =
        Ideal.Quotient.mk J (p.eval b) := fun p b ↦ by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  rw [← hgf, hev, mk_mem_maximalIdeal_quotient_iff] at h₁
  rw [← hgf, Polynomial.derivative_map, hev] at h₂
  obtain ⟨a, ha, hab⟩ := HenselianLocalRing.is_henselian g hg b₀ h₁ (hunit _ h₂)
  refine ⟨Ideal.Quotient.mk J a, ?_, ?_⟩
  · rw [← hgf, Polynomial.IsRoot, hev, ha.eq_zero, map_zero]
  · rw [← map_sub, mk_mem_maximalIdeal_quotient_iff]
    exact hab

end Quot

section QuotientHenselization

variable {L B : Type u} [CommRing L] [IsLocalRing L] [CommRing B] [IsLocalRing B]
variable {π : L →+* B} (hπ : Function.Surjective π)

theorem ker_le_maximalIdeal_of_surjective : RingHom.ker π ≤ maximalIdeal L := by
  intro x hx
  by_contra h
  have hu : IsUnit x := by rwa [mem_maximalIdeal, mem_nonunits_iff, not_not] at h
  have := hu.map π
  rw [RingHom.mem_ker.mp hx] at this
  exact not_isUnit_zero this

include hπ in

theorem exists_mem_maximalIdeal_of_surjective (b : B) (hb : b ∈ maximalIdeal B) :
    ∃ l ∈ maximalIdeal L, π l = b := by
  obtain ⟨l, rfl⟩ := hπ b
  refine ⟨l, ?_, rfl⟩
  by_contra h
  have hu : IsUnit l := by rwa [mem_maximalIdeal, mem_nonunits_iff, not_not] at h
  exact (mem_maximalIdeal _).mp hb (hu.map π)

theorem map_mem_maximalIdeal_of_surjective (hπ : Function.Surjective π) {l : L}
    (hl : l ∈ maximalIdeal L) : π l ∈ maximalIdeal B := by
  by_contra h
  have hu : IsUnit (π l) := by rwa [mem_maximalIdeal, mem_nonunits_iff, not_not] at h
  obtain ⟨u, hu'⟩ := hu
  obtain ⟨m, hm⟩ := hπ (u⁻¹ : Bˣ)
  have h1 : π (l * m) = 1 := by rw [map_mul, ← hu', hm, Units.mul_inv]
  have h2 : l * m ∈ maximalIdeal L := Ideal.mul_mem_right _ _ hl
  have h3 : 1 - l * m ∈ RingHom.ker π := by rw [RingHom.mem_ker, map_sub, h1, map_one, sub_self]
  have h4 := ker_le_maximalIdeal_of_surjective h3
  have := add_mem h2 h4
  rw [add_sub_cancel] at this
  exact (maximalIdeal.isMaximal L).ne_top ((Ideal.eq_top_iff_one _).mpr this)

local notation "Lh" => pairHenselization (maximalIdeal L)

local notation "Bh" => pairHenselization (maximalIdeal B)

/-- The ideal `(ker π) L^h`. -/
abbrev kerMapH (π : L →+* B) : Ideal Lh :=
  (RingHom.ker π).map (algebraMap L Lh)

/-- The map `B → L^h ⧸ (ker π) L^h`. -/
def quotToQ : B →+* Lh ⧸ kerMapH π :=
  (Ideal.Quotient.lift (RingHom.ker π) ((Ideal.Quotient.mk (kerMapH π)).comp (algebraMap L Lh))
    (fun l hl ↦ by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ hl)).comp
    (RingHom.quotientKerEquivOfSurjective hπ).symm.toRingHom

omit [IsLocalRing B] in
theorem quotToQ_apply (l : L) :
    quotToQ hπ (π l) = Ideal.Quotient.mk (kerMapH π) (algebraMap L Lh l) := by
  have : (RingHom.quotientKerEquivOfSurjective hπ).symm (π l) =
      Ideal.Quotient.mk (RingHom.ker π) l := by
    apply (RingHom.quotientKerEquivOfSurjective hπ).injective
    rw [RingEquiv.apply_symm_apply, RingHom.quotientKerEquivOfSurjective_apply_mk]
  simp only [quotToQ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, this,
    Ideal.Quotient.lift_mk]

/-- The `B`-algebra structure on `L^h ⧸ (ker π) L^h`. -/
abbrev algebraQ : Algebra B (Lh ⧸ kerMapH π) := (quotToQ hπ).toAlgebra

/-- The `L`-algebra structure on `B^h` through `π`. -/
abbrev algebraLBh (π : L →+* B) : Algebra L Bh := ((algebraMap B Bh).comp π).toAlgebra

end QuotientHenselization

end WeilConjectures.ArtinApprox


