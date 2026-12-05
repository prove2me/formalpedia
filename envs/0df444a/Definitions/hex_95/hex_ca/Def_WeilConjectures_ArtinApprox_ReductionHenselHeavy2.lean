-- Prove2me | Definitions.hex_95.hex_ca.Def_WeilConjectures_ArtinApprox_ReductionHenselHeavy2
-- name    : WeilConjectures_ArtinApprox_ReductionHenselHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:41:51.523165+00:00
-- url     : https://prove2.me/theorems/95caf4a6-3551-5ad0-b663-473276dca134
-- title:
--   The henselization of a quotient is the quotient of the henselization
-- statement:
--   The file introduces `pairHenselizationEquivOfRetraction`: an isomorphism $A^h\cong R$ for a henselian local $A$-algebra $R$ with $IR\subseteq\mathfrak m_R$ and a compatible retraction $R\to A^h$; and `pairHenselizationQuotientEquiv`: the ring isomorphism $B^h\cong L^h/(\ker\pi)L^h$ for $\pi:L\to B$ surjective.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.ArtinApprox.pairHenselization_algHom_ext` (imported as a statement).
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 156.2 (tag 05WQ), p. 426. Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.1 (tag 0A02), p. 34. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_1c.hex_cf.Thm_WeilConjectures_ArtinApprox_pairHenselization_algHom_ext
import Definitions.hex_ce.hex_1b.Def_WeilConjectures_ArtinApprox_ReductionHenselHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The henselization of a quotient is the quotient of the henselization -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open IsLocalRing
open WeilConjectures.Etale.Henselization

namespace WeilConjectures.ArtinApprox

universe u

section Recognition

variable {A : Type u} [CommRing A] {I : Ideal A} [I.IsMaximal]
variable {R : Type u} [CommRing R] [Algebra A R] [HenselianLocalRing R]

/-- Recognition of the henselization: `A^h ≃ R` from a compatible retraction. -/
def pairHenselizationEquivOfRetraction (hIR : I.map (algebraMap A R) ≤ maximalIdeal R)
    (g : R →+* pairHenselization I)
    (hg : g.comp (algebraMap A R) = algebraMap A (pairHenselization I))
    (hlg : ((pairHenselizationLift hIR : pairHenselization I →ₐ[A] R) : _ →+* R).comp g =
      RingHom.id R) :
    pairHenselization I ≃+* R where
  toFun := pairHenselizationLift hIR
  invFun := g
  left_inv x := by
    let φ : pairHenselization I →ₐ[A] pairHenselization I :=
      { g.comp (pairHenselizationLift hIR : pairHenselization I →+* R) with
        commutes' := fun a ↦ by
          change g (pairHenselizationLift hIR (algebraMap A _ a)) = _
          rw [AlgHom.commutes, ← RingHom.comp_apply, hg] }
    have := pairHenselization_algHom_ext map_le_maximalIdeal_pairHenselization φ
      (AlgHom.id A _)
    exact AlgHom.congr_fun this x
  right_inv y := RingHom.congr_fun hlg y
  map_mul' := map_mul _
  map_add' := map_add _

end Recognition

section QuotientHenselization

variable {L B : Type u} [CommRing L] [IsLocalRing L] [CommRing B] [IsLocalRing B]
variable {π : L →+* B} (hπ : Function.Surjective π)

local notation "Lh" => pairHenselization (maximalIdeal L)

local notation "Bh" => pairHenselization (maximalIdeal B)

/-- The ring isomorphism `B^h ≃ L^h ⧸ (ker π) L^h`. -/
def pairHenselizationQuotientEquiv : Bh ≃+* Lh ⧸ kerMapH π :=
  letI := algebraQ hπ
  pairHenselizationEquivOfRetraction (map_maximalIdeal_le_Q hπ) (quotLiftLB hπ)
    (by
      refine RingHom.ext fun b ↦ ?_
      obtain ⟨l, rfl⟩ := hπ b
      rw [RingHom.comp_apply]
      change quotLiftLB hπ (quotToQ hπ (π l)) = _
      rw [quotToQ_apply, quotLiftLB_mk, liftLB_algebraMap])
    (by
      refine Ideal.Quotient.ringHom_ext ?_

      have hIR : (maximalIdeal L).map (algebraMap L (Lh ⧸ kerMapH π)) ≤
          maximalIdeal (Lh ⧸ kerMapH π) := by
        rw [Ideal.map_le_iff_le_comap]
        intro l hl
        exact mk_algebraMap_mem_maximalIdeal hl
      let φ : Lh →ₐ[L] Lh ⧸ kerMapH π :=
        { (((pairHenselizationLift (map_maximalIdeal_le_Q hπ) : Bh →ₐ[B] Lh ⧸ kerMapH π) :
            Bh →+* Lh ⧸ kerMapH π).comp (quotLiftLB hπ)).comp (Ideal.Quotient.mk _) with
          commutes' := fun l ↦ by
            change pairHenselizationLift (map_maximalIdeal_le_Q hπ)
              (quotLiftLB hπ (Ideal.Quotient.mk _ (algebraMap L Lh l))) = _
            rw [quotLiftLB_mk, liftLB_algebraMap, AlgHom.commutes]
            change quotToQ hπ (π l) = _
            rw [quotToQ_apply]
            rfl }
      have := pairHenselization_algHom_ext hIR φ (Ideal.Quotient.mkₐ L _)
      exact RingHom.ext fun x ↦ AlgHom.congr_fun this x)

end QuotientHenselization

end WeilConjectures.ArtinApprox


