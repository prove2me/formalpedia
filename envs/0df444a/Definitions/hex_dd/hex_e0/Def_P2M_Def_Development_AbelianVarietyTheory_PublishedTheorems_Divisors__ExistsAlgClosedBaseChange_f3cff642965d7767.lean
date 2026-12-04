-- Prove2me | Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T10:29:21.53617+00:00
-- url     : https://prove2.me/theorems/dde0fccd-c403-5fc1-8ca3-775512a15c9c
-- title:
--   Exists Alg Closed Base Change
-- statement:
--   Definitions and structural lemmas for Exists Alg Closed Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsAlgClosedBaseChange.lean

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_9f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNonzeroLocusFormMap
import Theorems.hex_42.hex_70.Thm_GlobalTheory_ProjSpace_triv_nef_not_big
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter Asymptotics
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.CechPic
namespace GlobalTheory.Published
def NefProductNonneg : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (X : Scheme.{0}) [Algebra k Γ(X, ⊤)] (d : ℕ),
    IsProjOver (strHom k X) → topologicalKrullDim X = d →
    ∀ N : Fin d → LB X, (∀ i, IsNef k (N i)) → 0 ≤ interNum k (structureModule X) N
def NefBigIff : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (X : Scheme.{0}) [IsIntegral X] [Algebra k Γ(X, ⊤)]
    (D : ℕ), IsProjOver (strHom k X) → topologicalKrullDim X = D →
    ∀ N : LB X, IsNef k N → (IsBig k N ↔ 0 < topSelfIntersection k N D)
def NefRiemannRoch : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (X : Scheme.{0}) [Algebra k Γ(X, ⊤)] (D : ℕ),
    IsProjOver (strHom k X) → topologicalKrullDim X = D →
    ∀ L : LB X, IsNef k L →
      (fun m : ℕ => (lbH0 k (lbPow L m) : ℝ) - (topSelfIntersection k L D : ℝ) * (m : ℝ) ^ D / D.factorial)
        =O[atTop] fun m : ℕ => (m : ℝ) ^ ((D : ℤ) - 1)
def NefNumerics : Prop := NefProductNonneg ∧ NefBigIff ∧ NefRiemannRoch
section AnyField
variable {k : Type} [Field k] {X : Scheme.{0}} [Algebra k Γ(X, ⊤)] {D : ℕ}
end AnyField
open GlobalTheory.ProjSpace in

example (k : Type) [Field k] (d : ℕ) :
    IsIntegral (PSpace k (d + 1)) ∧ IsProjOver (strHom k (PSpace k (d + 1))) ∧
    topologicalKrullDim (PSpace k (d + 1)) = (d + 1 : ℕ) ∧
    IsNef k (O1 k (d + 1)) ∧ IsBig k (O1 k (d + 1)) ∧
    IsNef k (LB.triv (PSpace k (d + 1))) ∧ ¬ IsBig k (LB.triv (PSpace k (d + 1))) := by
  rw [strHom_eq (algebraMap_top_eq k (d + 1))]
  exact ⟨inferInstance, isProjOver_str k _, topologicalKrullDim_eq k _, isNef_twistingSheaf k _, isBig_twistingSheaf k _,
    (triv_nef_not_big k d).1, (triv_nef_not_big k d).2.2⟩
end GlobalTheory.Published


