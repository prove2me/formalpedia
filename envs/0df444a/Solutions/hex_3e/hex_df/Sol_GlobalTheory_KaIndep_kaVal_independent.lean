-- Prove2me | solution 1 for GlobalTheory.KaIndep.kaVal_independent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:28:24.444236+00:00
-- url     : https://prove2.me/submissions/e3bddc4e-01b6-4deb-9862-b88d55c4279d

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChange
import Definitions.hex_4f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAfterDvrExtension
import Definitions.hex_26.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAfterDvrExtensionStatement
import Definitions.hex_97.hex_df.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantEqOfIndependentGenericTuplesStatement
import Definitions.hex_69.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantBaseChangeStatement
import Definitions.hex_7d.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAlgClosedTransversalStatement
import Definitions.hex_a6.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_GenericSectionsMeetTransversallyStatement
import Definitions.hex_21.hex_14.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantFromIntersectionUniqueStatement
import Definitions.hex_a4.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsAlgHomOfIsTranscendenceBasis
import Definitions.hex_46.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantIndependentOfSections
import Theorems.hex_17.hex_80.Thm_GlobalTheory_KaIndep_valAt_map
import Theorems.hex_bf.hex_c8.Thm_GlobalTheory_KaIndep_valAt_unique
import Theorems.hex_82.hex_db.Thm_GlobalTheory_KaIndep_exists_valAt
import Theorems.hex_61.hex_d1.Thm_GlobalTheory_KaIndep_valAt_generic
import Theorems.hex_4e.hex_c4.Thm_GlobalTheory_KaIndep_valAt_lift
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_6a.hex_f9.Thm_GlobalTheory_DiscrJacGlobal_main
import Theorems.hex_cf.hex_ec.Thm_GlobalTheory_GenericValue_exists_value
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_9a.hex_fa.Thm_GlobalTheory_KeyBasis_main
import Theorems.hex_25.hex_97.Thm_GlobalTheory_KeyRow_main
import Theorems.hex_21.hex_c3.Thm_GlobalTheory_KeyVia_main
import Theorems.hex_8a.hex_08.Thm_GlobalTheory_KosResidueExact_main
import Theorems.hex_4b.hex_86.Thm_GlobalTheory_RelBasisFibre_main
import Theorems.hex_5e.hex_86.Thm_GlobalTheory_SectionsProduct_main
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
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
open GlobalTheory GlobalTheory.KaIndep
variable {K : Type} [Field K] {x : KeyIn K} {n : ℕ}
variable {b : Fin (n ^ x.P.g) → RR x n}
variable {l l' : ℕ} {al : ℕ → Matrix (Fin 4) (Fin 4) ℤ}
namespace GlobalTheory.KaIndep
theorem _root_.solution : Out.Laws → ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : KeyIn K) (n l l' : ℕ) (al : ℕ → Matrix (Fin 4) (Fin 4) ℤ), admitted x.P.g n l l' al → ∃ κ : Kˣ, (∀ (K' : Type) [Field K'] [IsAlgClosed K'] (f : K →+* K') (x' : KeyIn K') (s' : Fin x'.P.g → RR x' n) (κ' : K'ˣ), KeyPB x' x f → KaVal x' n l l' al s' κ' → (κ' : K') = f κ) ∧ ∃ (K' : Type) (_ : Field K') (_ : IsAlgClosed K') (f : K →+* K') (x' : KeyIn K') (φ : _) (w : _) (s' : Fin x'.P.g → RR x' n) (κ' : K'ˣ), KeyVia x' x f φ w ∧ KaVal x' n l l' al s' κ' := by
  intro hL K _ _ _ x n l l' al hA
  obtain ⟨⟨b, hb⟩, hpull⟩ := GlobalTheory.KeyBasis.main hL K x n (by have := hA.1; omega)
  obtain ⟨κ0, hall, hgen⟩ := GlobalTheory.GenericValue.exists_value (K := K)
    (fun (R : Type) [CommRing R] [Algebra K R] (T : Fin x.P.g × Fin (n ^ x.P.g) → R) (a : R) =>
      ValAt b l l' al R T a)
    (valAt_map (b := b) hL hA) (valAt_unique (b := b) hL hA) (exists_valAt (b := b) hL hA hb)
    (valAt_generic (b := b) hL hA hb) (valAt_lift (b := b) hL hA)
  obtain ⟨xG, sG, κG, hfG, hkG, hG⟩ := hgen
  have hκ0 : κ0 ≠ 0 := by
    rintro rfl
    rw [map_zero] at hG
    exact κG.ne_zero hG.symm
  refine ⟨Units.mk0 κ0 hκ0, ?_, ?_⟩
  · intro K' _ _ f x' s' κ' hx' hk'
    letI : Algebra K K' := f.toAlgebra
    obtain ⟨φ, w, H⟩ := (GlobalTheory.KeyVia.main K K' x x' f).1.1 hx'
    obtain ⟨_, hg, _⟩ := id H
    have M := (GlobalTheory.KeyVia.main K K' x x' f).2 φ w H
    choose b' hb' _ using fun k => M.1 n (b k)
    have hbas : IsBasis x' b' := (hpull b hb K' f x' φ w b' H hb')
    choose c hc _ using fun i : Fin x.P.g => hbas (s' (i.cast hg.symm))
    have hf : Framed b (algebraMap K K') (fun p => c p.1 p.2) x' s' := by
      refine ⟨φ, w, hg, b', H, hb', fun i => ?_⟩
      have e : (i.cast hg).cast hg.symm = i := Fin.ext rfl
      have h1 := hc (i.cast hg)
      rw [e] at h1
      exact h1
    have h2 := hall K' (fun p => c p.1 p.2) κ' ⟨x', s', κ', hf, hk', rfl⟩
    rw [h2, Units.val_mk0]
    rfl
  · obtain ⟨φ, w, hg, b', H, -, -⟩ := hfG
    exact ⟨_, inferInstance, inferInstance, algebraMap K _, xG, φ, w, sG, κG, H, hkG⟩
end GlobalTheory.KaIndep
