-- Prove2me | Definitions.hex_92.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_MultiplicityOne_CompOfBis
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_MultiplicityOne_CompOfBis
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T09:26:12.299484+00:00
-- url     : https://prove2.me/theorems/92a891d1-b177-5a51-8900-612abe47cf86
-- title:
--   Comp Of Bis
-- statement:
--   Definitions and structural lemmas for Comp Of Bis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/MultiplicityOne/CompOfBis.lean

import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun
namespace UpperTheory.V.Z.Mult
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
abbrev Cp (σ : Submodule ℂ (UA E n → ℂ)) (w : Pl E) (τ : SmIrr (GLw n w)) : Prop :=
  IsCompAlong σ (locU n w) ((cLoc w).comp (locU n w).subtype) τ.ρ
def At (π : CuspSub E n) (σ : Submodule ℂ (UA E n → ℂ)) : Prop :=
  ∀ᶠ w : Pl E in cofinite, IsSplitAt w → ∃ (τ : SmIrr (GLw n w)) (B : Multiset ℂˣ), Cp σ w τ ∧ HasSatGL w τ.ρ B ∧ (CG.mk π).HasSat w B
def IsDec (S : Set (Pl E)) (lam : InfinitePlace E → DomWeight n) (K' : ∀ w : Pl E, Subgroup (UL n w)) {ι : Type}
    (σ : ι → Submodule ℂ (UA E n → ℂ)) : Prop :=
  (∀ i, IsAutRepU (σ i) ∧ (∀ v, HasWeightAt (σ i) v.embedding (lam v)) ∧ σ i ⊓ fixed (RF E n) (globLev S K') ≠ ⊥) ∧
    iSupIndep (fun i => σ i ⊓ fixed (RF E n) (globLev S K')) ∧ (⨆ i, σ i ⊓ fixed (RF E n) (globLev S K')) = forms S lam K'
def CompOf : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], GlobalTheory.BCT.Unr E → ∀ n : ℕ, 1 ≤ n → n ≤ 4 → ∀ π : CuspSub E n,
  (CG.mk π).IsRegAlg → GlobalTheory.ContraPair.DualIsConj π → ∀ σ : Submodule ℂ (UA E n → ℂ), IsAutRepU σ →
    (∀ w : Pl E, ¬ IsSplitAt w → IsUnramU σ w) → At π σ → ∀ w, IsSplitAt w → ∀ τ, π.IsLocComp w τ → Cp σ w τ
def Mult : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], GlobalTheory.BCT.Unr E → ∀ n : ℕ, 1 ≤ n → n ≤ 4 → ∀ lam : InfinitePlace E → DomWeight n,
  ∃ a : ℕ, 0 < a ∧ ∀ π : CuspSub E n, (CG.mk π).IsRegAlg → GlobalTheory.ContraPair.DualIsConj π →
    (∀ v, π.HasInfChar v.embedding (infOfWeight (lam v))) → (∀ w, ¬ IsSplitAt w → ∃ B, (CG.mk π).HasSat w B) →
    ∀ S : Set (Pl E), IsSection S → ∀ K' : ∀ w : Pl E, Subgroup (UL n w),
      IsLevelFam (fun w : Pl E => MonoidHom.id (UL n w)) (KL n) K' → (∀ w, ¬ IsSplitAt w → K' w = KL n w) →
      (∀ w ∈ S, IsSplitAt w → ∃ τ, π.IsLocComp w τ ∧ fixed (τ.ρ.comp (UL n w).subtype) (K' w) ≠ ⊥) →
      ∀ (ι : Type) [Fintype ι] (σ : ι → Submodule ℂ (UA E n → ℂ)), IsDec S lam K' σ → Nat.card {i // At π (σ i)} = a
end UpperTheory.V.Z.Mult


