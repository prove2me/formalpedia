-- Prove2me | Definitions.hex_18.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAbelianSchemeThick
-- name    : Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAbelianSchemeThick
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T07:10:18.507598+00:00
-- url     : https://prove2.me/theorems/188b5735-f837-5944-8f79-84497388c73e
-- title:
--   Is Abelian Scheme Thick
-- statement:
--   Definitions and structural lemmas for Is Abelian Scheme Thick, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/IsAbelianSchemeThick.lean

import Mathlib
import Definitions.hex_26.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegUnif
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_ef.hex_0d.Def_Development_AbelianVarietyTheory_BlockTheory_UniformisationCharts_CanonicalRigidImages
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_f1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineOpenAndBijectiveOfWeightUnits
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_23.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMemCommonChart
import Definitions.hex_7a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusStableAffineOpenFunctionsWeightGraded
import Definitions.hex_cf.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LocallyTrivialTorusQuotientFlatSurjectiveCosets
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val


set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.GtCoordCompare
section Refine
variable {X Y Y' : Scheme.{0}} {L : LB X} {K K' : Type} [Fintype K] [Fintype K']
def Refines (M : LB Y) (L : LB X) (φ : K → (Y ⟶ X)) (ε : K → ℤ) : Prop :=
  ∃ σ : M.ι → K → L.ι, (∀ i, M.U i ≤ LB.wchart L φ (σ i)) ∧
    ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (i j : M.ι), r z ∈ M.U i → r z ∈ M.U j →
      gm r z (M.U i ⊓ M.U j) (M.g i j) = trF φ ε r z (σ i) (σ j)
theorem Refines.div {M M' : LB Y} {φ : K → (Y ⟶ X)} {ε : K → ℤ} {φ' : K' → (Y ⟶ X)} {ε' : K' → ℤ}
    (h : Refines M L φ ε) (h' : Refines M' L φ' ε') :
    Refines (LB.div M M') L (Sum.elim φ φ') (Sum.elim ε fun k => - ε' k) := by
  obtain ⟨σ, le, hg⟩ := h
  obtain ⟨σ', le', hg'⟩ := h'
  refine ⟨fun p => Sum.elim (σ p.1) (σ' p.2), fun p y hy => Set.mem_iInter.2 ?_, fun Z r z p q hp hq => ?_⟩
  · rintro (k | k)
    exacts [Set.mem_iInter.1 (le _ hy.1) k, Set.mem_iInter.1 (le' _ hy.2) k]
  · refine (gm_div M' M r z p q ⟨hp, hq⟩).trans ?_
    rw [hg Z r z _ _ hp.1 hq.1, hg' Z r z _ _ hp.2 hq.2, trF, trF, trF, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, zpow_neg, Finset.prod_inv_distrib]
    rfl
end Refine
section Present
variable {S : Scheme.{0}}
end Present
section Data
variable {R : Type} [CommRing R] [IsDomain R] (I : Ideal R) (D : DegPre R) (e : ℕ)
abbrev bundle (χ : D.X) : LB (thickObj R I e D.P.A).left :=
  LB.LinComb D.P.L (Y := (thickObj R I e D.P.A).left) (D.Oφ (D.prBe I e) χ) Oε
end Data
abbrev GermFn (Y : Scheme.{0}) := ∀ (Z : Scheme.{0}) (_ : Z ⟶ Y) (z : Z), (Z.presheaf.stalk z)ˣ
section
variable {P G B : Scheme.{0}} (q : G ⟶ B) (a p : P ⟶ G)
def HasGen (N : LB B) (c : GermFn P) : Prop :=
  ∃ s : ∀ j, Γ(G, q ⁻¹ᵁ N.U j)ˣ,
    (∀ (Z : Scheme.{0}) (r : Z ⟶ G) (z : Z) (j j' : N.ι), q (r z) ∈ N.U j → q (r z) ∈ N.U j' →
      gm r z _ (s j') = gm (r ≫ q) z _ (N.g j j') * gm r z _ (s j)) ∧
    ∀ (Z : Scheme.{0}) (r : Z ⟶ P) (z : Z) (j : N.ι), q (p (r z)) ∈ N.U j →
      gm (r ≫ a) z _ (s j) = c Z r z * gm (r ≫ p) z _ (s j)
variable {q a p}
end
section Datum
variable {S : Scheme.{0}}
noncomputable def wt (X : Type) [AddCommGroup X] (G : Over S) (χ : X) :
    GermFn (splitTorus S X ⊗ G).left :=
  fun _ r z => gm (r ≫ (fst (splitTorus S X) G).left) z ⊤ (charUnit S X χ)
variable {E : SplitExt S} {G : Over S} [GrpObj G] (d : E.GtDatum G)
noncomputable abbrev act : splitTorus S E.X ⊗ G ⟶ G :=
  lift (fst (splitTorus S E.X) G ≫ d.i) (snd (splitTorus S E.X) G) ≫ μ[G]
attribute [local instance] SplitExt.free SplitExt.finite
end Datum
end GlobalTheory.GtCoordCompare


