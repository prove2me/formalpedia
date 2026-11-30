-- Prove2me | Definitions.hex_b4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesCentreEigenfunctionsDiscreteSeries
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesCentreEigenfunctionsDiscreteSeries
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:58:20.754899+00:00
-- url     : https://prove2.me/theorems/b4c62961-d399-5c37-b1fb-85e143b288c3
-- title:
--   Psi Entries Centre Eigenfunctions Discrete Series
-- statement:
--   Definitions and structural lemmas for Psi Entries Centre Eigenfunctions Discrete Series, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PsiEntriesCentreEigenfunctionsDiscreteSeries.lean

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_bd.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhiCentreEigenfunctionDiscreteSeriesStatement
import Definitions.hex_38.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiRestrictionHolomorphicNearOneStatement
import Definitions.hex_55.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesRealAnalyticStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
noncomputable section
namespace GlobalTheory.Dec.PsiEig
variable {n : ℕ}
local notation "Mt" => Matrix (Fin n) (Fin n) ℂ
section Linfty
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
  Matrix.linftyOpNormedSpace
end Linfty
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def LocAn (ε : Fin n → Bool) (f : Mt → ℂ) : Prop :=
  ∀ g, inUJ ε g → ∃ F : Mt → ℂ, AnalyticAt ℝ F g ∧ ∀ᶠ z in 𝓝 g, inUJ ε z → f z = F z
def Om3 (n : ℕ) : Set ((Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) × Matrix (Fin n) (Fin n) ℂ) :=
  {x | x.1.1 * x.2 * x.1.2 ∈ Omega n}
def Dz (Z : Mt) (G : (Mt × Mt) × Mt → ℂ) : (Mt × Mt) × Mt → ℂ :=
  fun x => fderiv ℂ G x (0, x.2 * Z)
def Dw (w : List (Fin n × Fin n)) (G : (Mt × Mt) × Mt → ℂ) : (Mt × Mt) × Mt → ℂ :=
  w.foldr (fun p G => Dz (Matrix.single p.1 p.2 1) G) G
def pk {ε : Fin n → Bool} (k : KG ε) : Mt × Mt := ((toMK k)⁻¹, toMK k)
def intK {ε : Fin n → Bool} (c : KG ε → ℂ) (G : (Mt × Mt) × Mt → ℂ) (z : Mt) : ℂ :=
  ∫ k, G (pk k, z) * c k ∂(muK ε)
end GlobalTheory.Dec.PsiEig


