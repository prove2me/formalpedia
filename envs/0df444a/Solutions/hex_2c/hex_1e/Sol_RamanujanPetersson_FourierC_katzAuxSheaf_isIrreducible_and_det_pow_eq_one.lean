-- Prove2me | solution 1 for RamanujanPetersson.FourierC.katzAuxSheaf_isIrreducible_and_det_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T16:29:01.605481+00:00
-- url     : https://prove2.me/submissions/e07432a6-80a9-41d0-87bd-b66ae27007d5

import Mathlib
import Definitions.hex_01.hex_ac.Def_RPLib_FX_FourC_008
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtFinite RamanujanPetersson.EtSpecial RamanujanPetersson.FourierA RamanujanPetersson.AuxSheaf RamanujanPetersson.FourierC

theorem solution
    (p : ℕ) [Fact p.Prime] (Fq K : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field K] [IsAlgClosed K]
    [Algebra Fq K] [Algebra.IsAlgebraic Fq K] (l : ℕ) [Fact l.Prime] (hlp : l ≠ p)
    (N e r : ℕ) (hN : 1 < N) (hpN : ¬ p ∣ N)
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O) (hϖ : Irreducible ϖ)
    (E : Type) [Field E] [Algebra O E] [IsFractionRing O E]
    (TF : Type) [AddCommGroup TF] [Module O TF] [Module.Free O TF] [IsPrecomplete (Ideal.span {ϖ}) TF]
    (TG : Type) [AddCommGroup TG] [Module O TG] [Module.Free O TG] [Module.Finite O TG]
    (ρF : Representation O (P1K K) TF) (ρG : Representation O (P2K K) TG)
    (L : ∀ n : ℕ, 1 ≤ n → KatzLevel Fq K l N e r ϖ ρF ρG n) :
    ((repE E ρF).IsIrreducible → (repE E ρG).IsIrreducible) ∧
      ∀ g : P2K K, LinearMap.det (ρG g) ^ Nat.card (IsLocalRing.ResidueField O)ˣ = 1 := by
  classical
  have hcK : CharP K p := charP_of_injective_algebraMap (algebraMap Fq K).injective p
  have : ExpChar K p := ExpChar.prime Fact.out
  have : PerfectRing K p := PerfectField.toPerfectRing p
  have hl : (l : K) ≠ 0 := fun h0 =>
    hlp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : l.Prime)).1 ((CharP.cast_eq_zero_iff K p l).1 h0)).symm
  have hpN' : ¬ ringChar Fq ∣ N := by rwa [ringChar.eq Fq p]
  have hne : Ideal.span {ϖ} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact hϖ.not_isUnit
  have : IsHausdorff (Ideal.span {ϖ}) TG := IsHausdorff.of_isLocalRing _ _ hne
  have : IsHausdorff (Ideal.span {ϖ}) O := IsHausdorff.of_isLocalRing _ _ hne
  refine ⟨fun h => ?_, det_auxR_lat_pow_eq_one p hlp L⟩
  have hF : IrrOver E ρF := fun X hX => by
    rcases h.eq_bot_or_eq_top (⟨X, hX⟩ : Subrepresentation (repE E ρF)) with h1 | h1
    · exact Or.inl (congrArg Subrepresentation.toSubmodule h1)
    · exact Or.inr (congrArg Subrepresentation.toSubmodule h1)
  have hG : IrrOver E ρG := irrOver_auxR p hl hN hpN' hϖ E L hF
  have hTF : Nontrivial TF := by
    by_contra hcon
    rw [not_nontrivial_iff_subsingleton] at hcon
    obtain ⟨X, Y, hXY⟩ := h.toNontrivial
    refine hXY (Subrepresentation.toSubmodule_injective ?_)
    have : Subsingleton (TensorProduct O E TF) := inferInstance
    exact Subsingleton.elim _ _
  have hTG : Nontrivial TG := by
    have hF' : IsIrrLat ϖ ρF := (isIrrLat_iff_irrOver E hϖ ρF).2 hF
    obtain ⟨n, hn, hlev⟩ := exists_level (ϖ := ϖ) (ρ := ρF) (fun n => by
      let M := L (n + 1) (by omega)
      have h1 : Finite (stalk M.Λ (twSh Fq K M.Λ M.ψ N M.F) (GenBr.genPt K[X])) :=
        RamanujanPetersson.EtCupA.finite_stalk (isLisse_twSh Fq K M.Λ M.ψ N M.F M.lisse) (geomPtAt _)
      exact finite_quot_of_isRed M.redF) hF'
    let M := L n hn
    have : RingHomSurjective M.φ := ⟨M.surj⟩
    have h1 : Module.Finite M.Λ (stalk M.Λ (twSh Fq K M.Λ M.ψ N M.F) (GenBr.genPt K[X])) :=
      (isLisse_twSh Fq K M.Λ M.ψ N M.F M.lisse).finite_stalkF (geomPtAt _)
    have h2 := isIrrFree_auxR Fq K M.ψ p l hl M.m M.lpow M.max M.pow M.min M.hψ M.F M.lisse M.basis N e r M.count hN hpN' M.brk
      (isIrrFree_of_isIrrFreeRep K K[X] (FractionRing K[X]) (isLisse_twSh Fq K M.Λ M.ψ N M.F M.lisse)
        (twSh_not_isZero Fq K M.ψ N M.F M.basis) (isIrrFreeRep_of_level M.max M.min M.redF hlev))
    by_contra hcon
    rw [not_nontrivial_iff_subsingleton] at hcon
    have h3 : Subsingleton (stalk M.Λ (auxR Fq K M.Λ M.ψ M.F N e 1) (GenBr.genPt (MvPolynomial (Fin 2) K))) :=
      M.redG.surj.subsingleton
    obtain ⟨y, hy⟩ := exists_closedPt (MvPolynomial (Fin 2) K)
    have h6 : Subsingleton (stalk M.Λ (auxR Fq K M.Λ M.ψ M.F N e 1) y) :=
      (spMap_bijective K (MvPolynomial (Fin 2) K) y hy (M.lisG.lisseAt y)).1.subsingleton
    exact h2.2.1 (isZero_of_closedPt K (MvPolynomial (Fin 2) K) _ M.lisG y hy (ModuleCat.isZero_iff_subsingleton.2 h6))
  have hE : Nontrivial (TensorProduct O E TG) := by
    have h1 : Function.Injective (fun t : TG => (1 : E) ⊗ₜ[O] t) := by
      have h2 : Function.Injective (LinearMap.rTensor TG (Algebra.linearMap O E)) :=
        Module.Flat.rTensor_preserves_injective_linearMap _ (IsFractionRing.injective O E)
      intro t t' ht
      have h3 := @h2 (1 ⊗ₜ t) (1 ⊗ₜ t') (by
        rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one]
        exact ht)
      exact (TensorProduct.lid O TG).symm.injective (by simpa using h3)
    exact h1.nontrivial
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h0 => ?_⟩, eq_bot_or_eq_top := fun X => ?_ }
  · exact bot_ne_top (α := Submodule E (TensorProduct O E TG)) (congrArg Subrepresentation.toSubmodule h0)
  · rcases hG X.toSubmodule (fun g v hv => X.apply_mem_toSubmodule g hv) with h1 | h1
    · exact Or.inl (Subrepresentation.toSubmodule_injective h1)
    · exact Or.inr (Subrepresentation.toSubmodule_injective h1)
