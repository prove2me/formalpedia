-- Prove2me | solution 1 for Polynomial.exists_continuousMulEquiv_galois_maxUnramified_away_algClosed_geometric
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-11-28T02:58:56.457033+00:00
-- url     : https://prove2.me/submissions/4ba75d5d-dad0-486b-b033-9ae261d1d90f

import Mathlib
import Definitions.hex_50.hex_21.Def_RPLib_FX_EtPi1Punct_02

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

namespace RamanujanPetersson.EtPi1PunctU

open Polynomial IntermediateField CurveCoh Places RamanujanPetersson.EtPi1Geo RamanujanPetersson.EtPi1Punct

theorem unram_iff (A K : Type) [CommRing A] [Field K] [Algebra A K]
    (L : IntermediateField K (AlgebraicClosure K)) :
    IsUnramifiedSub A K L ↔ ∀ P : Ideal (integralClosure A L), P.IsPrime → ∀ σ : L ≃ₐ[K] L,
      (∀ b : integralClosure A L, ∃ c ∈ P, (c : L) = σ b - b) → σ = 1 := by
  refine forall_congr' fun P => forall_congr' fun _ => ?_
  rw [Subgroup.eq_bot_iff_forall]
  refine forall_congr' fun σ => imp_congr_left ?_
  rw [AddSubgroup.mem_inertia]
  refine forall_congr' fun b => ⟨fun h => ⟨_, h, rfl⟩, fun ⟨c, hc, he⟩ => ?_⟩
  have : c = σ • b - b := Subtype.ext he
  rwa [← this]

theorem maxUnram_eq (A K : Type) [CommRing A] [Field K] [Algebra A K] :
    maxUnram A K = ⨆ L : {L : IntermediateField K (AlgebraicClosure K) //
        FiniteDimensional K L ∧ IsGalois K L ∧
        ∀ P : Ideal (integralClosure A L), P.IsPrime →
          ∀ σ : L ≃ₐ[K] L,
            (∀ b : integralClosure A L, ∃ c ∈ P, (c : L) = σ b - b) → σ = 1}, L.1 := by
  have hset : unramSet A K =
      {L : IntermediateField K (AlgebraicClosure K) | FiniteDimensional K L ∧ IsGalois K L ∧
        ∀ P : Ideal (integralClosure A L), P.IsPrime →
          ∀ σ : L ≃ₐ[K] L,
            (∀ b : integralClosure A L, ∃ c ∈ P, (c : L) = σ b - b) → σ = 1} := by
    ext L
    exact and_congr Iff.rfl (and_congr Iff.rfl (unram_iff A K L))
  rw [maxUnram, hset]
  rfl

theorem main
    (Fq : Type) [Field Fq] [Fintype Fq] (g : Polynomial Fq) (hg : g ≠ 0)
    [Algebra (Localization.Away g) (RatFunc Fq)]
    [IsScalarTower (Polynomial Fq) (Localization.Away g) (RatFunc Fq)]
    (k : Type) [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k]
    (FK : Type) [Field FK] [Algebra (Localization.Away (g.map (algebraMap Fq k))) FK]
    [IsFractionRing (Localization.Away (g.map (algebraMap Fq k))) FK]
    (KU : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq)))
    (hKU : KU = ⨆ L : {L : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq)) //
        FiniteDimensional (RatFunc Fq) L ∧ IsGalois (RatFunc Fq) L ∧
        ∀ P : Ideal (integralClosure (Localization.Away g) L), P.IsPrime →
          ∀ σ : L ≃ₐ[RatFunc Fq] L,
            (∀ b : integralClosure (Localization.Away g) L, ∃ c ∈ P, (c : L) = σ b - b) → σ = 1}, L.1)
    (KUk : IntermediateField FK (AlgebraicClosure FK))
    (hKUk : KUk = ⨆ L : {L : IntermediateField FK (AlgebraicClosure FK) //
        FiniteDimensional FK L ∧ IsGalois FK L ∧
        ∀ P : Ideal (integralClosure (Localization.Away (g.map (algebraMap Fq k))) L), P.IsPrime →
          ∀ σ : L ≃ₐ[FK] L,
            (∀ b : integralClosure (Localization.Away (g.map (algebraMap Fq k))) L,
              ∃ c ∈ P, (c : L) = σ b - b) → σ = 1}, L.1)
    (Γ : Subgroup (KU ≃ₐ[RatFunc Fq] KU))
    (hΓ : ∀ σ : KU ≃ₐ[RatFunc Fq] KU, σ ∈ Γ ↔
      ∀ x : KU, (∃ n : ℕ, 0 < n ∧ x ^ (Fintype.card Fq) ^ n = x) → σ x = x) :
    ∃ ι : KUk ≃+* KU,
      (∀ P : Polynomial Fq,
        ι (algebraMap FK KUk (algebraMap (Localization.Away (g.map (algebraMap Fq k))) FK
            (algebraMap (Polynomial k) (Localization.Away (g.map (algebraMap Fq k)))
              (P.map (algebraMap Fq k))))) =
          algebraMap (RatFunc Fq) KU (algebraMap (Polynomial Fq) (RatFunc Fq) P)) ∧
      (∀ x : KU, (∃ n : ℕ, 0 < n ∧ x ^ (Fintype.card Fq) ^ n = x) →
        ∃ c : k, ι (algebraMap FK KUk (algebraMap (Localization.Away (g.map (algebraMap Fq k))) FK
            (algebraMap (Polynomial k) (Localization.Away (g.map (algebraMap Fq k)))
              (Polynomial.C c)))) = x) ∧
      ∃ e : (KUk ≃ₐ[FK] KUk) ≃ₜ* Γ,
        ∀ (σ : KUk ≃ₐ[FK] KUk) (x : KU), (e σ : KU ≃ₐ[RatFunc Fq] KU) x = ι (σ (ι.symm x))  := by
  classical
  obtain ⟨p, hchar⟩ := CharP.exists Fq
  have := hchar
  have : Fact p.Prime := ⟨CharP.char_is_prime Fq p⟩
  obtain ⟨e, -, hq⟩ := FiniteField.card Fq p
  -- the `Fq[T]_g`-algebra structure of `Fq(T)` is the lib's `T`-structure `algAF`
  have hinst : ‹Algebra (Localization.Away g) (RatFunc Fq)› =
      (algAF hg : Algebra (Localization.Away g) (Fg Fq g)) := by
    refine Algebra.algebra_ext _ _ fun r => RingHom.congr_fun ?_ r
    refine IsLocalization.ringHom_ext (Submonoid.powers g) (RingHom.ext fun P => ?_)
    rw [RingHom.comp_apply, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
    exact (algAF_algebraMap hg P).symm
  subst hinst
  letI : Algebra (Localization.Away g) (RatFunc Fq) := algAF hg
  have hKU' : KU = maxUnram (Rfin Fq (Fg Fq g)) (Fg Fq g) :=
    (hKU.trans (maxUnram_eq (Localization.Away g) (RatFunc Fq)).symm).trans (hUg hg)
  subst hKU'
  have hKUk' : KUk = maxUnram (AK k g) FK := hKUk.trans (maxUnram_eq _ _).symm
  subst hKUk'
  have hΓ' : Γ = pi1geo (Rfin Fq (Fg Fq g)) (Fg Fq g) (Fintype.card Fq) := by
    ext σ
    exact hΓ σ
  subst hΓ'
  refine ⟨iotaG p hg k FK, fun P => Subtype.ext (iotaG_tMap p hg k FK P), fun x hx => ?_,
    cmpG p hg k FK, fun σ x => ?_⟩
  · obtain ⟨n, hn, hxn⟩ := hx
    have hc : IsConst p (Subtype.val x : AlgebraicClosure (Fg Fq g)) := by
      refine ⟨(e : ℕ) * n, Nat.mul_pos e.pos hn, ?_⟩
      rw [pow_mul, ← hq]
      exact congrArg Subtype.val hxn
    letI : Algebra k (AlgebraicClosure (Fg Fq g)) :=
      ((iota0G p hg k FK).comp ((algebraMap FK (maxUnram (AK k g) FK)).comp
        ((algebraMap (AK k g) FK).comp ((algebraMap k[X] (AK k g)).comp C)))).toAlgebra
    obtain ⟨c, hc⟩ := exists_algebraMap_eq_of_isConst p k _ _ hc
    exact ⟨c, Subtype.ext ((coe_iotaG p hg k FK _).trans hc)⟩
  · have h := hrG p hg k FK σ ((iotaG p hg k FK).symm x)
    have h2 := congrArg (rG p hg k FK σ) ((iotaG p hg k FK).apply_symm_apply x)
    exact (h.trans h2).symm

end RamanujanPetersson.EtPi1PunctU

end

theorem solution
    (Fq : Type) [Field Fq] [Fintype Fq] (g : Polynomial Fq) (hg : g ≠ 0)
    [Algebra (Localization.Away g) (RatFunc Fq)]
    [IsScalarTower (Polynomial Fq) (Localization.Away g) (RatFunc Fq)]
    (k : Type) [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k]
    (FK : Type) [Field FK] [Algebra (Localization.Away (g.map (algebraMap Fq k))) FK]
    [IsFractionRing (Localization.Away (g.map (algebraMap Fq k))) FK]
    (KU : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq)))
    (hKU : KU = ⨆ L : {L : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq)) //
        FiniteDimensional (RatFunc Fq) L ∧ IsGalois (RatFunc Fq) L ∧
        ∀ P : Ideal (integralClosure (Localization.Away g) L), P.IsPrime →
          ∀ σ : L ≃ₐ[RatFunc Fq] L,
            (∀ b : integralClosure (Localization.Away g) L, ∃ c ∈ P, (c : L) = σ b - b) → σ = 1}, L.1)
    (KUk : IntermediateField FK (AlgebraicClosure FK))
    (hKUk : KUk = ⨆ L : {L : IntermediateField FK (AlgebraicClosure FK) //
        FiniteDimensional FK L ∧ IsGalois FK L ∧
        ∀ P : Ideal (integralClosure (Localization.Away (g.map (algebraMap Fq k))) L), P.IsPrime →
          ∀ σ : L ≃ₐ[FK] L,
            (∀ b : integralClosure (Localization.Away (g.map (algebraMap Fq k))) L,
              ∃ c ∈ P, (c : L) = σ b - b) → σ = 1}, L.1)
    (Γ : Subgroup (KU ≃ₐ[RatFunc Fq] KU))
    (hΓ : ∀ σ : KU ≃ₐ[RatFunc Fq] KU, σ ∈ Γ ↔
      ∀ x : KU, (∃ n : ℕ, 0 < n ∧ x ^ (Fintype.card Fq) ^ n = x) → σ x = x) :
    ∃ ι : KUk ≃+* KU,
      (∀ P : Polynomial Fq,
        ι (algebraMap FK KUk (algebraMap (Localization.Away (g.map (algebraMap Fq k))) FK
            (algebraMap (Polynomial k) (Localization.Away (g.map (algebraMap Fq k)))
              (P.map (algebraMap Fq k))))) =
          algebraMap (RatFunc Fq) KU (algebraMap (Polynomial Fq) (RatFunc Fq) P)) ∧
      (∀ x : KU, (∃ n : ℕ, 0 < n ∧ x ^ (Fintype.card Fq) ^ n = x) →
        ∃ c : k, ι (algebraMap FK KUk (algebraMap (Localization.Away (g.map (algebraMap Fq k))) FK
            (algebraMap (Polynomial k) (Localization.Away (g.map (algebraMap Fq k)))
              (Polynomial.C c)))) = x) ∧
      ∃ e : (KUk ≃ₐ[FK] KUk) ≃ₜ* Γ,
        ∀ (σ : KUk ≃ₐ[FK] KUk) (x : KU), (e σ : KU ≃ₐ[RatFunc Fq] KU) x = ι (σ (ι.symm x)) := by
  exact RamanujanPetersson.EtPi1PunctU.main Fq g hg k FK KU hKU KUk hKUk Γ hΓ
