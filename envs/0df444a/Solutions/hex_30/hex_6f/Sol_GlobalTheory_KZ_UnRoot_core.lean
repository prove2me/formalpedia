-- Prove2me | solution 1 for GlobalTheory.KZ.UnRoot.core
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:07:02.965051+00:00
-- url     : https://prove2.me/submissions/1fe55242-ccf3-4a3e-b146-a611acacc3cf

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_4f.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitMulPowOfKummerVanishesOnInertiaCurve
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
import Definitions.hex_6b.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqOneOfPowEqOne
import Definitions.hex_46.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemModularUnitsOfRootMemKummerAdjoin
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Theorems.hex_a4.hex_67.Thm_GlobalTheory_KumVal_exists_unit_of_kum_eq_zero
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Polynomial
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.UnRoot
theorem solution {k K L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k[X] K] [Algebra (RatFunc k) K]
    [IsScalarTower k[X] (RatFunc k) K] [Algebra.IsAlgebraic (RatFunc k) K] [Field L] [Algebra K L] [IsAlgClosure K L]
    (B : ValuationSubring L) (hB : ∀ p : k[X], algebraMap K L (algebraMap k[X] K p) ∈ B) {l : ℕ} (hl : 0 < l)
    (f : K) (hf : f ≠ 0) (θ : L) (hθ : θ ^ l = algebraMap K L f) (T : Finset K)
    (hT : ∀ φ : L →+* L, (∀ x, B.valuation x ≤ 1 → B.valuation (φ x - x) < 1) →
      (∀ t ∈ T, φ (algebraMap K L t) = algebraMap K L t) → φ θ = θ) :
    ∃ c : K, c ≠ 0 ∧ B.valuation (algebraMap K L (f / c ^ l)) = 1 := by
  classical
  let E : IntermediateField (RatFunc k) K := IntermediateField.adjoin (RatFunc k) ((insert f T : Finset K) : Set K)
  have hE : ∀ t ∈ insert f T, t ∈ E := fun t ht => IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 ht)
  haveI : FiniteDimensional (RatFunc k) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  haveI : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  haveI : Algebra.IsAlgebraic K L := IsAlgClosure.isAlgebraic
  haveI : Algebra.IsAlgebraic E K := inferInstance
  haveI : Module.IsTorsionFree E L := DivisionSemiring.to_moduleIsTorsionFree
  haveI : IsAlgClosure E L := ⟨inferInstance, Algebra.IsAlgebraic.trans E K L⟩
  haveI : CharZero K := charZero_of_injective_ringHom (algebraMap (RatFunc k) K).injective
  haveI : CharZero L := charZero_of_injective_ringHom (algebraMap K L).injective
  haveI : NeZero (l : L) := ⟨Nat.cast_ne_zero.2 hl.ne'⟩
  haveI : NeZero l := ⟨hl.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L l
  have hθ0 : θ ≠ 0 := by
    rintro rfl
    rw [zero_pow hl.ne'] at hθ
    exact hf ((map_eq_zero _).1 hθ.symm)
  obtain ⟨c, hc, hv⟩ := GlobalTheory.KumVal.exists_unit_of_kum_eq_zero k E L l ζ hl hζ ⟨f, hE f (Finset.mem_insert_self _ _)⟩ θ
    (fun h => hf (congrArg Subtype.val h)) hθ B (by
      intro x hx
      have hx' : IsIntegral k[X] x := hx
      obtain ⟨p, hp, hpx⟩ := hx'
      let ρ : k[X] →+* B := ((algebraMap K L).comp (algebraMap k[X] K)).codRestrict B hB
      have hi : IsIntegral B (algebraMap E L x) := by
        refine ⟨p.map ρ, hp.map ρ, ?_⟩
        rw [eval₂_map]
        have := congrArg (algebraMap E L) hpx
        rw [hom_eval₂, map_zero] at this
        exact this
      obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
      rw [← hy]; exact y.2)
    (fun g hg => GlobalTheory.NeedB.kum_eq_of hζ hθ0 0 (by
      have := hT (g : L →+* L) hg fun t ht => g.commutes ⟨t, hE t (Finset.mem_insert_of_mem ht)⟩
      simpa using this))
  refine ⟨c, fun h => hc (Subtype.ext h), ?_⟩
  exact hv
