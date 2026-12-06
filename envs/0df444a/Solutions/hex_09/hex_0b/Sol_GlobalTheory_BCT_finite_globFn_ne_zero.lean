-- Prove2me | solution 1 for GlobalTheory.BCT.finite_globFn_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:06:27.257682+00:00
-- url     : https://prove2.me/submissions/1d8250f6-7b26-4305-88ea-dd935f885fd3

import Mathlib
import Definitions.hex_04.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPtHomApply
import Definitions.hex_af.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeOperatorTestFamilyPreservesLevelForms
import Definitions.hex_02.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdelicUnitaryPointLocalComponentMemLocalUn
import Definitions.hex_ec.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparableCharpolyOfTestFunctionNeZeroRegularPlac
import Definitions.hex_ad.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexProd
import Definitions.hex_89.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteProductOfLocalFunctionsUnitaryNeZero
import Theorems.hex_8a.hex_42.Thm_GlobalTheory_BCT_HSupp_factor_ne_zero
import Theorems.hex_bf.hex_75.Thm_GlobalTheory_BCT_HSupp_toSub_cLoc_val
import Theorems.hex_b2.hex_bd.Thm_GlobalTheory_BCT_LevOpTmul_finite_supp
import Theorems.hex_8f.hex_06.Thm_GlobalTheory_BCT_mem_globLev_iff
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
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory.BCT.HSupp
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ (n : ℕ)
    (S : Set (Pl E)) (K' : ∀ w : Pl E, Subgroup (UL n w)),
    IsLevelFam (fun w : Pl E => MonoidHom.id (UL n w)) (KL n) K' → ∀ f : ∀ w : Pl E, UL n w → ℂ,
    IsTest (KL n) K' f → {q : finU E n ⧸ globLev S K' | globFn S f q.out ≠ 0}.Finite := by
  intro E _ _ _ hE n S K' hK f hf
  set F : Set (Pl E) := {w | ¬ (K' w = KL n w ∧ f w = (KL n w : Set (UL n w)).indicator 1)} with hF
  have hFfin : F.Finite := Filter.eventually_cofinite.1 (hK.2.and hf.2)
  have key := factor_ne_zero S K' hK.2 f hf.2
  have inK : ∀ x : finU E n, globFn S f x ≠ 0 → ∀ w ∈ S, w ∉ F →
      toSub (UL n w) (cLoc w (x : UA E n)) ∈ K' w := by
    intro x hx w hwS hwF
    simp only [hF, Set.mem_setOf_eq, not_not] at hwF
    have h := key x hx w hwS
    rw [hwF.2] at h
    rw [hwF.1]
    by_contra hc
    exact h (Set.indicator_of_notMem hc _)
  haveI : Finite ↥(F ∩ S) := (hFfin.inter_of_left S).to_subtype
  let Φ : finU E n ⧸ globLev S K' → ∀ w : ↥(F ∩ S), UL n w.1 ⧸ K' w.1 := fun q w =>
    (toSub (UL n w.1) (cLoc w.1 (q.out : UA E n)) : UL n w.1 ⧸ K' w.1)
  refine Set.Finite.of_injOn (f := Φ)
    (t := Set.pi Set.univ fun w : ↥(F ∩ S) => {c : UL n w.1 ⧸ K' w.1 | f w.1 c.out ≠ 0}) ?_ ?_
    (Set.Finite.pi fun w => LevOpTmul.finite_supp (hK.1 w.1).1 (hf.1 w.1).1)
  · intro q hq w _
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (K' w.1) (toSub (UL n w.1) (cLoc w.1 (q.out : UA E n)))
    change f w.1 (QuotientGroup.mk _ : UL n w.1 ⧸ K' w.1).out ≠ 0
    rw [hh, ((hf.1 w.1).2 h h.2 _).2]
    exact key _ hq w.1 w.2.2
  · intro q₁ hq₁ q₂ hq₂ he
    rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂]
    refine QuotientGroup.eq.2 ((mem_globLev_iff S K' _).2 fun w hwS => ?_)
    refine ⟨(toSub (UL n w) (cLoc w (q₁.out : UA E n)))⁻¹ * toSub (UL n w) (cLoc w (q₂.out : UA E n)), ?_, ?_⟩
    · by_cases hwF : w ∈ F
      · have := congrFun he ⟨w, hwF, hwS⟩
        exact QuotientGroup.eq.1 this
      · exact mul_mem (inv_mem (inK _ hq₁ w hwS hwF)) (inK _ hq₂ w hwS hwF)
    · rw [Subgroup.coe_mul, Subgroup.coe_inv, toSub_cLoc_val hE, toSub_cLoc_val hE, Subgroup.coe_mul,
        Subgroup.coe_inv, map_mul, map_inv]
