-- Prove2me | solution 1 for GlobalTheory.KeyGeneric.finZ_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:22:08.422635+00:00
-- url     : https://prove2.me/submissions/30d60667-e958-48ca-9f5f-6219e49d09f5

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChange
import Definitions.hex_95.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_GenericSectionsMeetTransversally
import Definitions.hex_35.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LinearMapCompEqOnSmulOfEq
import Definitions.hex_a8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusOfVia
import Definitions.hex_1e.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAlgClosedTransversal
import Definitions.hex_b5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantEqOfIndependentGenericTuples
import Theorems.hex_6f.hex_93.Thm_GlobalTheory_KeyGeneric_keyVia_cancel
import Theorems.hex_ab.hex_fd.Thm_GlobalTheory_KeyGeneric_exists_coords
import Theorems.hex_dd.hex_7a.Thm_GlobalTheory_KeyGeneric_exists_field
import Theorems.hex_ad.hex_db.Thm_GlobalTheory_KeyGeneric_secVia_of_coords
import Theorems.hex_86.hex_d2.Thm_GlobalTheory_KeyGeneric_finZ_of_generic
import Theorems.hex_43.hex_8e.Thm_GlobalTheory_BoxSpan_exists_coords
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_6a.hex_f9.Thm_GlobalTheory_DiscrJacGlobal_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_a2.hex_28.Thm_GlobalTheory_KaLift_keyVia_cancel
import Theorems.hex_9a.hex_fa.Thm_GlobalTheory_KeyBasis_main
import Theorems.hex_31.hex_31.Thm_GlobalTheory_KeyKa_finZ_of_line_towards_generic
import Theorems.hex_e5.hex_d2.Thm_GlobalTheory_KeyLine_keyVia_cancel
import Theorems.hex_29.hex_77.Thm_GlobalTheory_KeyPow_keyIn_baseChange
import Theorems.hex_25.hex_97.Thm_GlobalTheory_KeyRow_main
import Theorems.hex_21.hex_c3.Thm_GlobalTheory_KeyVia_main
import Theorems.hex_8a.hex_08.Thm_GlobalTheory_KosResidueExact_main
import Theorems.hex_4b.hex_86.Thm_GlobalTheory_RelBasisFibre_main
import Theorems.hex_5e.hex_86.Thm_GlobalTheory_SectionsProduct_main
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KeyGeneric
namespace GlobalTheory.KeyGeneric
theorem _root_.solution (hL : Out.Laws) {k K : Type} [Field k] [Field K] [IsAlgClosed K] [Algebra k K] {x : KeyIn k}
    {x' : KeyIn K} {φ w} {n : ℕ} {b : Fin (n ^ x.P.g) → RR x n} {b' : Fin (n ^ x.P.g) → RR x' n}
    {U : Fin x'.P.g × Fin (n ^ x.P.g) → K} {V : Fin (n ^ x.P.g) → K} {s σ : Fin x'.P.g → RR x' n} {s₁ : RR x' n}
    (hn : 4 ≤ n) (h : KeyVia x' x (algebraMap k K) φ w) (hb : IsBasis x b) (hb' : ∀ j, SecVia x' x φ w (b' j) (b j))
    (hT : AlgebraicIndependent k (Sum.elim V U)) (hs : ∀ i, Coords x' b' (fun j => U (i, j)) (s i).f)
    (hs₁ : Coords x' b' V s₁.f) (i₀ : Fin x'.P.g) (t : K) (hσ : ∀ i, i ≠ i₀ → (σ i).f = (s i).f)
    (hσ₀ : ∀ c, (show Γ(x'.P.A.left, x'.P.L.U c) from (σ i₀).f c) =
      GlobalTheory.AbLaw.cst x'.P.A.hom _ (1 - t) * (show Γ(x'.P.A.left, x'.P.L.U c) from (s i₀).f c) +
        GlobalTheory.AbLaw.cst x'.P.A.hom _ t * (show Γ(x'.P.A.left, x'.P.L.U c) from s₁.f c)) : FinZ x' σ := by
  obtain ⟨E, U', hE, hU', hUi, hVi⟩ := exists_field hT
  obtain ⟨y, hy⟩ := GlobalTheory.KeyPow.keyIn_baseChange hL.polBaseChange k E x (algebraMap k E)
  obtain ⟨φ₁, w₁, h₁⟩ := (GlobalTheory.KeyVia.main k E x y _).1.1 hy
  have h' : KeyVia x' x ((algebraMap E K).comp (algebraMap k E)) φ w := by
    rw [← IsScalarTower.algebraMap_eq]; exact h
  obtain ⟨φ₂, w₂, h₂, hc⟩ := keyVia_cancel h₁ h'
  choose b₁ hb₁ using fun j => (((GlobalTheory.KeyVia.main k E x y _).2 φ₁ w₁ h₁).1 n (b j)).exists
  have hb₂ : ∀ j, SecVia x' y φ₂ w₂ (b' j) (b₁ j) := fun j => hc n _ _ _ (hb₁ j) (hb' j)
  have hB : IsBasis y b₁ := (GlobalTheory.KeyBasis.main hL k x n (by omega)).2 b hb E _ y φ₁ w₁ b₁ h₁ hb₁
  choose r hr using fun i : Fin x'.P.g => exists_coords y b₁ fun j => U' (i, j)
  have hg₁ : y.P.g = x.P.g := h₁.2.1
  have hg₂ : x'.P.g = y.P.g := h₂.2.1
  have hfin : FinZ y r := finZ_of_generic hL hg₂.symm hn h₁ hb hb₁ hUi hr
  have hrs : ∀ i, SecVia x' y φ₂ w₂ (s i) (r i) := fun i => secVia_of_coords h₂ hb₂ (hr i) <| by
    have e : (fun j => algebraMap E K (U' (i, j))) = fun j => U (i, j) := funext fun j => hU' _
    rw [e]; exact hs i
  have key : ∀ (N : ℕ) (_ : n ^ y.P.g = N) (b₁ : Fin N → RR y n) (b' : Fin N → RR x' n) (V : Fin N → K),
      IsBasis y b₁ → (∀ j, SecVia x' y φ₂ w₂ (b' j) (b₁ j)) → AlgebraicIndependent E V → Coords x' b' V s₁.f →
      FinZ x' σ := by
    rintro N rfl b₁ b' V hB hb₂ hVi hs₁
    refine GlobalTheory.KeyKa.finZ_of_line_towards_generic hL E K y x' φ₂ w₂ n b₁ b' _ r σ i₀ (s i₀) s₁ V t hn h₂ hB hb₂ hfin hVi (fun i hi => ?_) (hrs i₀)
      hs₁ hσ₀
    have e := hσ i hi
    intro j a hh
    rw [e]
    exact hrs i j a hh
  exact key _ (by rw [hg₁]) b₁ b' V hB hb₂ hVi hs₁
end GlobalTheory.KeyGeneric
