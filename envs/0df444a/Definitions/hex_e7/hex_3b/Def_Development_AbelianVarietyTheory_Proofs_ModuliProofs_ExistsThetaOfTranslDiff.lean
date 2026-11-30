-- Prove2me | Definitions.hex_e7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaOfTranslDiff
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaOfTranslDiff
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T08:20:12.54435+00:00
-- url     : https://prove2.me/theorems/e73b3c06-25af-4b9f-8d1d-c889e000faf2
-- title:
--   Exists Theta Of Transl Diff
-- statement:
--   Definitions and structural lemmas for Exists Theta Of Transl Diff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsThetaOfTranslDiff.lean

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_15.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PrimitiveCocycle
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_23.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIsGenTranslDiffComp
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.DescendedPrincipal
open CommutatorPairing
section Gen
variable {X Y : Scheme.{0}} {N N' : LB X} {K : Type} [Fintype K] {φ : K → (Y ⟶ X)} {ε : K → ℤ}
theorem trF_div {Z : Scheme.{0}} (r : Z ⟶ Y) (z : Z) {j j' : K → N.ι × N'.ι}
    (hj : r z ∈ LB.wchart (LB.div N N') φ j) (hj' : r z ∈ LB.wchart (LB.div N N') φ j') :
    trF (L := LB.div N N') φ ε r z j j' = trF φ ε r z (fun k => (j k).1) (fun k => (j' k).1) *
      (trF φ ε r z (fun k => (j k).2) (fun k => (j' k).2))⁻¹ := by
  unfold trF
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← inv_zpow, ← mul_zpow]
  exact congrArg (· ^ ε k) (gm_div N' N (r ≫ φ k) z (j k) (j' k)
    ⟨Set.mem_iInter.1 hj k, Set.mem_iInter.1 hj' k⟩)
def chartPullDiv (N N' : LB X) (φ : K → (Y ⟶ X)) (ε : K → ℤ) :
    ChartPull (LB.LinComb (LB.div N N') φ ε) (LB.div (LB.LinComb N φ ε) (LB.LinComb N' φ ε)) (𝟙 Y) :=
  have le : ∀ j : K → N.ι × N'.ι, LB.wchart (LB.div N N') φ j ≤
      LB.wchart N φ (fun k => (j k).1) ⊓ LB.wchart N' φ (fun k => (j k).2) := fun j y hy =>
    ⟨Set.mem_iInter.2 fun k => (Set.mem_iInter.1 hy k).1, Set.mem_iInter.2 fun k => (Set.mem_iInter.1 hy k).2⟩
  { idx := fun j => (fun k => (j k).1, fun k => (j k).2)
    le := le
    g := fun y j j' hj hj' => (gm_linComb (LB.div N N') φ ε (𝟙 Y) y j j' hj hj').trans
      ((trF_div (𝟙 Y) y hj hj').trans (Eq.symm
        ((gm_div (LB.LinComb N' φ ε) (LB.LinComb N φ ε) (𝟙 Y) y (fun k => (j k).1, fun k => (j k).2)
          (fun k => (j' k).1, fun k => (j' k).2) ⟨le j hj, le j' hj'⟩).trans
          (congrArg₂ (fun a b => a * b⁻¹) (gm_linComb N φ ε (𝟙 Y) y _ _ (le j hj).1 (le j' hj').1)
            (gm_linComb N' φ ε (𝟙 Y) y _ _ (le j hj).2 (le j' hj').2))))) }
end Gen
section Pairing
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
end Pairing
section Main
variable {k : Type} [Field k] {P : PolAV (Sp k)} {n : ℕ} {B : Over (Sp k)} [GrpObj B] {ψ : P.A ⟶ B} [IsMonHom ψ]
  {M : LB B.left}
end Main
end GlobalTheory.DescendedPrincipal
namespace GlobalTheory
end GlobalTheory


