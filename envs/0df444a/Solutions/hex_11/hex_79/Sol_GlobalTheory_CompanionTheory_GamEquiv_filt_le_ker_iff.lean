-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GamEquiv.filt_le_ker_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:38:24.659686+00:00
-- url     : https://prove2.me/submissions/85499859-78e1-42f8-9e03-77fd1312e022

import Mathlib
import Definitions.hex_12.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_LocalFunctionalEquationFinite
import Definitions.hex_65.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GammaFactorTransportRingEquiv
import Theorems.hex_4d.hex_37.Thm_GlobalTheory_CompanionTheory_GamEquiv_um_surjective
import Theorems.hex_d8.hex_f1.Thm_GlobalTheory_CompanionTheory_GamEquiv_mem_filt_iff
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel Topology NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GamEquiv
variable {F F' : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
variable (φ : F ≃+* F') (h1 : Continuous φ) (h2 : Continuous φ.symm)
include h1 h2
namespace GlobalTheory.CompanionTheory.GamEquiv
theorem _root_.solution (μ : F'ˣ →* ℂˣ) (n : ℕ) :
    unitFiltrationUnits F n ≤ (μ.comp (um φ)).ker ↔ unitFiltrationUnits F' n ≤ μ.ker := by
  constructor
  · intro h v hv
    obtain ⟨u, rfl⟩ := um_surjective φ v
    exact h ((mem_filt_iff φ h1 h2 n u).mp hv)
  · intro h u hu
    exact h ((mem_filt_iff φ h1 h2 n u).mpr hu)
end GlobalTheory.CompanionTheory.GamEquiv
