-- Prove2me | solution 1 for RamanujanPetersson.EtPD2B.exists_natural_surjective_hc_four_affinePlane_coinvariants
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:17:06.413899+00:00
-- url     : https://prove2.me/submissions/3e3a8dbc-aaf9-4e9c-92f4-ade42a864833

import Mathlib
import Definitions.hex_68.hex_a9.Def_RPLib_FX_EtPD2B_010
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2C
  RamanujanPetersson.EtArithA RamanujanPetersson.EtArtinVan.Lisse RamanujanPetersson.EtPD2B

theorem solution
    (K : Type) [Field K] [IsAlgClosed K] (FK : Type) [Field FK] [Algebra (MvPolynomial (Fin 2) K) FK]
    [IsFractionRing (MvPolynomial (Fin 2) K) FK] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
    (l m : ℕ) (hl : l.Prime) (hlK : (l : K) ≠ 0) (hΛ : ((l ^ m : ℕ) : Λ) = 0) :
    ∃ c : ∀ (G : EtSh Λ (Spec (CommRingCat.of (MvPolynomial (Fin 2) K)))) (hG : IsLisse Λ G),
        (An.cpt K 2).Hc Λ Set.univ ((pull (a2Iso K).hom Λ).obj G) 4 →ₗ[Λ]
          coinvA (MvPolynomial (Fin 2) K) FK G hG,
      (∀ (G : EtSh Λ (Spec (CommRingCat.of (MvPolynomial (Fin 2) K)))) (hG : IsLisse Λ G),
        Function.Surjective (c G hG)) ∧
      ∀ (G G' : EtSh Λ (Spec (CommRingCat.of (MvPolynomial (Fin 2) K)))) (hG : IsLisse Λ G)
        (hG' : IsLisse Λ G') (φ : G ⟶ G') (x : (An.cpt K 2).Hc Λ Set.univ ((pull (a2Iso K).hom Λ).obj G) 4),
        c G' hG' (hcMapU Λ (An.cpt K 2) ((pull (a2Iso K).hom Λ).map φ) 4 x) =
          (coinvMapA (MvPolynomial (Fin 2) K) FK hG hG' φ).hom (c G hG x) := by
  haveI : Fact l.Prime := ⟨hl⟩
  obtain ⟨p, hp⟩ := ExpChar.exists K
  have hΛ' : ∀ x : Λ, (l ^ m) • x = 0 := fun x => by rw [nsmul_eq_mul, hΛ, zero_mul]
  exact ⟨fun G hG => cA2 K Λ p l hlK m hΛ' FK G hG,
    fun G hG => cA2_surjective K Λ p l hlK m hΛ' FK G hG,
    fun G G' hG hG' φ x => cA2_natural K Λ p l hlK m hΛ' FK hG hG' φ x⟩
