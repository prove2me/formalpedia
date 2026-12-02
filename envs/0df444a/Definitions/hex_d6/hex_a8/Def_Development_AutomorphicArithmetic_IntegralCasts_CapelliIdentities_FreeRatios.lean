-- Prove2me | Definitions.hex_d6.hex_a8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FreeRatios
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FreeRatios
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T09:37:07.695742+00:00
-- url     : https://prove2.me/theorems/d6a89546-6e62-5b5a-8c9e-08e15623e459
-- title:
--   Free Ratios
-- statement:
--   Definitions and structural lemmas for Free Ratios, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FreeRatios.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
@[reducible] noncomputable def UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.G.{u_1, u_2} :
    (F : Type u_1) → (Ω : Type u_2) → [inst : Field F] → [inst_1 : Field Ω] → [Algebra F Ω] → Type u_2 :=
    fun (F : Type u_1) (Ω : Type u_2) [Field F] [Field Ω] [Algebra F Ω] ↦ Gal(Ω/F)
@[reducible] noncomputable def UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.Qbar :
    (l : ℕ) → [Fact (Nat.Prime l)] → Type :=
    fun (l : ℕ) [Fact (Nat.Prime l)] ↦ PadicAlgCl l
noncomputable def UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.Dec.{u_1, u_2} :
    {F : Type u_1} →
      {Ω : Type u_2} →
        [inst : Field F] →
          [inst_1 : Field Ω] → [inst_2 : Algebra F Ω] → ValuationSubring Ω → Subgroup (UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.G F Ω) :=
    fun {F : Type u_1} {Ω : Type u_2} [Field F] [Field Ω] [Algebra F Ω] (A : ValuationSubring Ω) ↦
      ValuationSubring.decompositionSubgroup F A
noncomputable def UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.cycZ.{u_1, u_2} :
    (F : Type u_1) →
      (Ω : Type u_2) →
        [inst : Field F] →
          [inst_1 : Field Ω] →
            [inst_2 : Algebra F Ω] → (l : ℕ) → [inst_3 : Fact (Nat.Prime l)] → UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.G F Ω →* ℤ_[l]ˣ :=
    fun (F : Type u_1) (Ω : Type u_2) [Field F] [Field Ω] [Algebra F Ω] (l : ℕ) [Fact (Nat.Prime l)] ↦
      (cyclotomicCharacter Ω l).comp (MulSemiringAction.toRingAut (UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.G F Ω) Ω)
noncomputable def UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.FreeRatios :
    {κ ι : Type} → [inst : Field κ] → (ι → κˣ) → Prop :=
    fun {κ ι : Type} [Field κ] (α : ι → κˣ) ↦ ∀ (i j : ι), i ≠ j → ∀ (m : ℕ), (0 : ℕ) < m → α i ^ m ≠ α j ^ m
noncomputable def UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.mat :
    {H k : Type} → [inst : Group H] → [inst_1 : CommRing k] → {n : ℕ} → (H →* GL (Fin n) k) → H →* Matrix (Fin n) (Fin n) k :=
    fun {H k : Type} [Group H] [CommRing k] {n : ℕ} (r : H →* GL (Fin n) k) ↦
      (Units.coeHom (Matrix (Fin n) (Fin n) k)).comp r
noncomputable def UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.FreeAt :
    (l : ℕ) →
      [inst : Fact (Nat.Prime l)] →
        {F Ω : Type} →
          [inst_1 : Field F] →
            [inst_2 : Field Ω] →
              [inst_3 : Algebra F Ω] → {n : ℕ} → (UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.G F Ω →* GL (Fin n) (UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.Qbar l)) → Prop :=
    fun (l : ℕ) [Fact (Nat.Prime l)] {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {n : ℕ}
        (r : UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.G F Ω →* GL (Fin n) (UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.Qbar l)) ↦
      ∀ (A : ValuationSubring Ω),
        (A.valuation : Ω → A.ValueGroup) (↑l : Ω) < (1 : A.ValueGroup) →
          ∃ g ∈ UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.Dec A,
            (UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.cycZ F Ω l : UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.G F Ω → ℤ_[l]ˣ) g = (1 : ℤ_[l]ˣ) ∧
              ∃ (α : Fin n → (UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.Qbar l)ˣ),
                UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.FreeRatios α ∧
                  ((UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.mat r : UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.G F Ω → Matrix (Fin n) (Fin n) (UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.Qbar l))
                        g).charpoly =
                    ∏ i : Fin n,
                      (Polynomial.X -
                        (Polynomial.C : UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.Qbar l → Polynomial (UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.Qbar l))
                          (↑(α i) : UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.Qbar l))
noncomputable def UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.galEmb :
    (k E Ω : Type) →
      [inst : Field k] →
        [inst_1 : Field E] →
          [inst_2 : Field Ω] →
            [inst_3 : Algebra k Ω] →
              [inst_4 : Algebra E Ω] →
                [inst_5 : Algebra k E] → [IsScalarTower k E Ω] → UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.G E Ω →* UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.G k Ω :=
    fun (k E Ω : Type) [Field k] [Field E] [Field Ω] [Algebra k Ω] [Algebra E Ω] [Algebra k E] [IsScalarTower k E Ω] ↦
      AlgEquiv.restrictScalarsHom k


