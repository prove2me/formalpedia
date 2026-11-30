-- Prove2me | solution 1 for DeciSigma1.Entailment.disjEntailsIn_regular_iff_guarded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T14:28:49.148688+00:00
-- url     : https://prove2.me/submissions/bc535375-bac3-4bf7-bf25-988ad944b094

module
public import Definitions.hex_56.hex_80.Def_LeanPool_DeciSigma1_Entailment_Basic
public import Definitions.hex_27.hex_74.Def_LeanPool_DeciSigma1_Entailment_Embedding
public import Definitions.hex_d0.hex_52.Def_LeanPool_DeciSigma1_Full_Reduction_Transfer
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Set.Finite.Basic
public import Definitions.hex_52.hex_e5.Def_LeanPool_DeciSigma1_Entailment_Guard
public import Theorems.hex_c3.hex_cd.Thm_DeciSigma1_Entailment_disjEntailsIn_iff_guarded_of_classes
public import Theorems.hex_58.hex_e9.Thm_DeciSigma1_Entailment_exists_guard_of_univ
public import Theorems.hex_27.hex_40.Thm_DeciSigma1_Semantics_PrefixSet_subtrees_toTree_finite_iff
public import Theorems.hex_20.hex_32.Thm_DeciSigma1_Semantics_isRegularTree_univ


set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Entailment
open DeciSigma1.Constraints DeciSigma1.Constraints.TopFree DeciSigma1.Semantics
variable {n k : ℕ} {V : Type}
namespace DeciSigma1.Entailment
theorem _root_.solution {vs : List V} (hvs : ∀ v, v ∈ vs)
    (Γ : List (Lit n V)) (q : Fin k → V × V) :
    DisjEntailsIn IsRegularTree Γ q ↔
      Full.DisjEntailsIn Full.Models.RegularTop (fun _ => false) (guarded vs Γ)
        (guardedQueries q) :=
  disjEntailsIn_iff_guarded_of_classes PrefixSet.subtrees_toTree_finite_iff
    (fun ρ _ => exists_guard_of_univ isRegularTree_univ ρ) hvs Γ q
end DeciSigma1.Entailment
