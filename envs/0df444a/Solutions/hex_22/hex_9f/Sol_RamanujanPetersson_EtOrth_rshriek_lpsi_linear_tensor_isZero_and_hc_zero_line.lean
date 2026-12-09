-- Prove2me | solution 1 for RamanujanPetersson.EtOrth.rshriek_lpsi_linear_tensor_isZero_and_hc_zero_line
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T20:31:34.172556+00:00
-- url     : https://prove2.me/submissions/bc605504-14cf-4db3-bfbc-9cc482a0771f

import Mathlib
import Definitions.hex_1a.hex_60.Def_RPLib_FX_Lisse2D_011
import Definitions.hex_51.hex_fb.Def_RPLib_FX_Lisse2D_179

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth

theorem solution
    (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
    [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [Finite Λ]
    (l : ℕ) (hl : l.Prime) (hlK : (l : K) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)
    (ψ : AddChar Fq Λ) :
    (∀ (S : Scheme.{0}) [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]
      (g h : Γ(S, ⊤)) (M : EtSh Λ S),
      (∀ x : S, IsClosed ({x} : Set S) →
        ∃ r : ℕ, Nonempty (Module.Basis (Fin (r + 1)) Λ (((geomPtAt x).stalkF Λ).obj M))) →
      ∀ q : ℕ, q ≠ 2 →
        IsZero (((A1.cptOver K gS).Rshriek Λ q).obj
          (Lpsi Fq Λ ψ _ (ιP Fq K gS) (linP K gS g h) ⊗ (pull (pullback.snd (A1.toSpecK K) gS) Λ).obj M))) ∧
    (∀ (P l' : Γ(A1 K, ⊤)) (M : EtSh Λ (A1 K)), IsLisse Λ M →
      (∀ x : A1 K, IsClosed ({x} : Set (A1 K)) →
        ∃ r : ℕ, Nonempty (Module.Basis (Fin (r + 1)) Λ (((geomPtAt x).stalkF Λ).obj M))) →
      Subsingleton ((A1.cpt K).Hc Λ Set.univ
        (((A1.cptOver K (A1.toSpecK K)).Rshriek Λ 1).obj
          ((pull (pullbackSymmetry (A1.toSpecK K) (A1.toSpecK K)).hom Λ).obj
            (Lpsi Fq Λ ψ _ (ιP Fq K (A1.toSpecK K)) (linP K (A1.toSpecK K) P l') ⊗
              (pull (pullback.snd (A1.toSpecK K) (A1.toSpecK K)) Λ).obj M))) 0)) := by
  have : Fact l.Prime := ⟨hl⟩
  have hΛ' : ∀ x : Λ, (l ^ m) • x = 0 := fun x => by
    rw [nsmul_eq_mul, hΛ, zero_mul]
  obtain ⟨p, hp⟩ := ExpChar.exists K
  have hL := lpsiLin Fq K Λ ψ l hlK m hΛ'
  exact ⟨fun S _ gS _ g h M hM q hq => fovRel_isZero Fq K Λ ψ p l hlK m hΛ' gS hL g h M hM q hq,
    fun P l' M hMl hM => fovLine Fq K Λ ψ p l hlK m hΛ' hL P l' M hMl hM⟩
