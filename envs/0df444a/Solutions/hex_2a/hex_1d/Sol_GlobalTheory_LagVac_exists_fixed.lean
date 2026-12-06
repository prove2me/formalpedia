-- Prove2me | solution 1 for GlobalTheory.LagVac.exists_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T22:22:24.638501+00:00
-- url     : https://prove2.me/submissions/da4ea9c6-1169-4210-859b-58ae9668a7ef

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_1e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchroedingerEigenvectorCompactCocycle
import Definitions.hex_9c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergPreservesSchwartzBStatement
import Definitions.hex_2e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVacuumTransverseLagrangianLocalField
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_fa.hex_55.Thm_GlobalTheory_VacLoc_avg_fixed
import Theorems.hex_a6.hex_63.Thm_GlobalTheory_VacLoc_exists_twisted_sum_ne_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
open GlobalTheory GlobalTheory.LagVac
open GlobalTheory.WeilM GlobalTheory.VacLoc
namespace GlobalTheory.LagVac
theorem _root_.solution {A B X : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup X] [Module ℂ X]
    (π : A → X →ₗ[ℂ] X) (hπ : ∀ a b x, π (a + b) x = π a (π b x)) (S : B → X →ₗ[ℂ] X)
    (hS : ∀ b x, S b x = 0 → x = 0) (β : A → B → ℂ) (hβ1 : ∀ a a' b, β (a + a') b = β a b * β a' b)
    (hβ2 : ∀ a b b', β a (b + b') = β a b * β a b') (hconj : ∀ a b x, π a (S b x) = S b (β a b • π a x))
    (K : AddSubgroup A) (hK : ∀ a, a ∈ K ↔ ∀ b, β a b = 1) [Finite (A ⧸ K)] (P : Submodule ℂ X)
    (hPπ : ∀ a, ∀ x ∈ P, π a x ∈ P) (hPS : ∀ b, ∀ x ∈ P, S b x ∈ P) (φ : X) (hφ : φ ∈ P) (hφ0 : φ ≠ 0)
    (hfix : ∀ a ∈ K, π a φ = φ) : ∃ f ∈ P, f ≠ 0 ∧ ∀ a, π a f = f := by
  classical
  letI : Fintype (A ⧸ K) := Fintype.ofFinite _
  have hper : ∀ (b : B) (a : A), β (Quotient.out (a : A ⧸ K)) b = β a b := by
    intro b a
    have h : -a + Quotient.out (a : A ⧸ K) ∈ K :=
      QuotientAddGroup.eq.mp (QuotientAddGroup.out_eq' (a : A ⧸ K)).symm
    rw [show Quotient.out (a : A ⧸ K) = a + (-a + Quotient.out (a : A ⧸ K)) by abel, hβ1, (hK _).mp h b, mul_one]
  have hout0 : Quotient.out (0 : A ⧸ K) ∈ K :=
    (QuotientAddGroup.eq_zero_iff _).mp (QuotientAddGroup.out_eq' 0)
  let θ : B → AddChar (A ⧸ K) ℂ := fun b =>
    { toFun := fun q => β (Quotient.out q) b
      map_zero_eq_one' := (hK _).mp hout0 b
      map_add_eq_mul' := by
        intro q q'
        induction q using QuotientAddGroup.induction_on with | H a => ?_
        induction q' using QuotientAddGroup.induction_on with | H a' => ?_
        rw [← QuotientAddGroup.mk_add, hper, hper, hper, hβ1] }
  have hθ : ∀ w q, θ w q = β (Quotient.out q) w := fun _ _ => rfl
  have hθadd : ∀ w w', θ (w + w') = θ w * θ w' := by
    intro w w'
    ext q
    rw [AddChar.mul_apply, hθ, hθ, hθ, hβ2]
  have hθsep : ∀ q, (∀ w, θ w q = 1) → q = 0 := by
    intro q hq
    induction q using QuotientAddGroup.induction_on with | H a => ?_
    refine (QuotientAddGroup.eq_zero_iff a).mpr ((hK a).mpr fun w => ?_)
    have := hq w
    rwa [hθ, hper] at this
  have hc0 : π (Quotient.out (0 : A ⧸ K)) φ ≠ 0 := by rw [hfix _ hout0]; exact hφ0
  obtain ⟨w, hw⟩ := exists_twisted_sum_ne_zero θ hθadd hθsep (fun q => π (Quotient.out q) φ) hc0
  have hx : ∀ h ∈ K, π h (S w φ) = S w φ := by
    intro h hh
    rw [hconj, hfix h hh, (hK h).mp hh w, one_smul]
  refine ⟨∑ q : A ⧸ K, π (Quotient.out q) (S w φ), Submodule.sum_mem _ fun q _ => hPπ _ _ (hPS _ _ hφ),
    fun h0 => hw (hS w _ ?_), avg_fixed K π hπ _ hx⟩
  rw [map_sum, ← h0]
  exact Finset.sum_congr rfl fun q _ => (hconj _ _ _).symm
end GlobalTheory.LagVac
