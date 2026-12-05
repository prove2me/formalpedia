-- Prove2me | Definitions.hex_ce.hex_1b.Def_WeilConjectures_ArtinApprox_ReductionHenselHeavy1
-- name    : WeilConjectures_ArtinApprox_ReductionHenselHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:28:55.350871+00:00
-- url     : https://prove2.me/theorems/ce1ba4bd-913a-548c-9c3d-b58765396af2
-- title:
--   Henselization of a quotient: the maps between henselizations
-- statement:
--   In the same situation, the file registers that $L^h/(\ker\pi)L^h$ is henselian local, introduces `liftLB`: $L^h\to B^h$ and `quotLiftLB`: $L^h/(\ker\pi)L^h\to B^h$, and proves that `APIdeal` of $B^h$ along $\mathfrak m_BB^h$ is equivalent to `AP B^h`.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 156.2 (tag 05WQ), p. 426. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b7.hex_a5.Def_WeilConjectures_ArtinApprox_AlgPSUnivHeavy3
import Definitions.hex_4b.hex_3c.Def_WeilConjectures_ArtinApprox_ReductionHensel

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Henselization of a quotient: the maps between henselizations -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open IsLocalRing
open WeilConjectures.Etale.Henselization

namespace WeilConjectures.ArtinApprox

universe u

section Recognition

variable {A : Type u} [CommRing A] {I : Ideal A} [I.IsMaximal]
variable {R : Type u} [CommRing R] [Algebra A R] [HenselianLocalRing R]

theorem map_le_maximalIdeal_pairHenselization :
    I.map (algebraMap A (pairHenselization I)) ≤ maximalIdeal (pairHenselization I) :=
  (maximalIdeal_pairHenselization I).ge

end Recognition

section QuotientHenselization

variable {L B : Type u} [CommRing L] [IsLocalRing L] [CommRing B] [IsLocalRing B]
variable {π : L →+* B} (hπ : Function.Surjective π)

local notation "Lh" => pairHenselization (maximalIdeal L)

local notation "Bh" => pairHenselization (maximalIdeal B)

theorem kerMapH_ne_top : kerMapH π ≠ ⊤ := by
  intro h
  have hle : kerMapH π ≤ maximalIdeal Lh := by
    rw [maximalIdeal_pairHenselization]
    exact Ideal.map_mono ker_le_maximalIdeal_of_surjective
  rw [h] at hle
  exact (maximalIdeal.isMaximal Lh).ne_top (top_le_iff.mp hle)

/-- `L^h ⧸ (ker π) L^h` is henselian local. Registered as an instance. -/
instance henselianLocalRing_quotient_kerMapH :
    HenselianLocalRing (Lh ⧸ kerMapH π) :=
  henselianLocalRing_quotient _ kerMapH_ne_top

theorem mk_algebraMap_mem_maximalIdeal {l : L} (hl : l ∈ maximalIdeal L) :
    Ideal.Quotient.mk (kerMapH π) (algebraMap L Lh l) ∈ maximalIdeal (Lh ⧸ kerMapH π) := by
  rw [mk_mem_maximalIdeal_quotient_iff, maximalIdeal_pairHenselization]
  exact Ideal.mem_map_of_mem _ hl

theorem map_maximalIdeal_le_Q :
    letI := algebraQ hπ
    (maximalIdeal B).map (algebraMap B (Lh ⧸ kerMapH π)) ≤ maximalIdeal (Lh ⧸ kerMapH π) := by
  let := algebraQ hπ
  rw [Ideal.map_le_iff_le_comap]
  intro b hb
  obtain ⟨l, hl, rfl⟩ := exists_mem_maximalIdeal_of_surjective hπ b hb
  rw [Ideal.mem_comap]
  change quotToQ hπ (π l) ∈ _
  rw [quotToQ_apply]
  exact mk_algebraMap_mem_maximalIdeal hl

include hπ in
theorem map_maximalIdeal_le_Bh :
    letI := algebraLBh π
    (maximalIdeal L).map (algebraMap L Bh) ≤ maximalIdeal Bh := by
  let := algebraLBh π
  rw [Ideal.map_le_iff_le_comap]
  intro l hl
  rw [Ideal.mem_comap, maximalIdeal_pairHenselization]
  exact Ideal.mem_map_of_mem _ (map_mem_maximalIdeal_of_surjective hπ hl)

/-- The map `L^h → B^h` induced by `π`. -/
def liftLB : Lh →+* Bh :=
  letI := algebraLBh π
  (pairHenselizationLift (map_maximalIdeal_le_Bh hπ) : Lh →ₐ[L] Bh)

theorem liftLB_algebraMap (l : L) : liftLB hπ (algebraMap L Lh l) = algebraMap B Bh (π l) := by
  let := algebraLBh π
  exact (pairHenselizationLift (map_maximalIdeal_le_Bh hπ)).commutes l

/-- The induced map `L^h ⧸ (ker π) L^h → B^h`. -/
def quotLiftLB : Lh ⧸ kerMapH π →+* Bh :=
  Ideal.Quotient.lift (kerMapH π) (liftLB hπ) (fun x hx ↦ by
    have hle : kerMapH π ≤ RingHom.ker (liftLB hπ) := by
      rw [Ideal.map_le_iff_le_comap]
      intro l hl
      rw [Ideal.mem_comap, RingHom.mem_ker, liftLB_algebraMap, RingHom.mem_ker.mp hl, map_zero]
    exact hle hx)

theorem quotLiftLB_mk (x : Lh) : quotLiftLB hπ (Ideal.Quotient.mk _ x) = liftLB hπ x := rfl

end QuotientHenselization

theorem apIdeal_pairHenselization_iff {B : Type u} [CommRing B] [IsLocalRing B] :
    APIdeal (pairHenselization (maximalIdeal B))
        ((maximalIdeal B).map (algebraMap B (pairHenselization (maximalIdeal B)))) ↔
      AP (pairHenselization (maximalIdeal B)) := by
  rw [AP, maximalIdeal_pairHenselization]

end WeilConjectures.ArtinApprox


