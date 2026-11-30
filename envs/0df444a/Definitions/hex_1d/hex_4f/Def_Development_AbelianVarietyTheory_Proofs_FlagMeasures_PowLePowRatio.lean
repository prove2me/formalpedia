-- Prove2me | Definitions.hex_1d.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PowLePowRatio
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_PowLePowRatio
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T07:28:11.397549+00:00
-- url     : https://prove2.me/theorems/1d4fd9e0-be29-5ec8-909e-85133a5ca6b3
-- title:
--   Pow Le Pow Ratio
-- statement:
--   Definitions and structural lemmas for Pow Le Pow Ratio, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PowLePowRatio.lean

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_89.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_SubquotientSizeInequality
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizeProperties
import Definitions.hex_84.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistable
import Definitions.hex_d3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPoint
import Definitions.hex_05.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSizeEqLeast
import Definitions.hex_f9.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAndNcardLeProdOfLevels
import Definitions.hex_54.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PackingGeometricMeanSubspaces
import Definitions.hex_84.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRealSubmoduleBlockFinrankLe
import Definitions.hex_9e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSubmoduleSkewBlockFinrankLe
import Definitions.hex_46.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StarProjectionInfOrthogonalEqOfMemOrthogonal
import Definitions.hex_10.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFramesSubspace
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LoweringDifferenceOfIsometries
import Definitions.hex_62.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdFirstBlocksByLayers
import Definitions.hex_08.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerAddInnerEqZeroSpan
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open GlobalTheory.IndefiniteRowSideFullHecke.SubquotientSizeInequality
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.NearCount
abbrev Hn (n : ℕ) : Type := EuclideanSpace ℂ (Fin n)
def opM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Hn n →L[ℂ] Hn n :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
variable (I : AutInst) (x : I.GA)
abbrev pt (w : InfinitePlace I.E) (y : Fin I.n → I.E) : Hn I.n := ptAt (bas I) (frm I x) w y
abbrev sp (w : InfinitePlace I.E) (S : Submodule (𝓞 I.E) (Fin I.n → I.E)) : Submodule ℂ (Hn I.n) :=
  spanAt (bas I) (frm I x) w S
def op (w : InfinitePlace I.E) (φ : Matrix (Fin I.n) (Fin I.n) I.E) : Hn I.n →L[ℂ] Hn I.n :=
  opM ((frm I x w)⁻¹ * φ.map w.embedding * frm I x w)
def sg (w : InfinitePlace I.E) : Hn I.n →L[ℂ] Hn I.n := opM (Jm (I.ε (w.comap (algebraMap I.F I.E))))
abbrev hf (y z : Fin I.n → I.E) : I.E := Formalism.UG.hform (starRingEnd I.E) I.J y z
def rho (G : ℕ → Submodule (𝓞 I.E) (Fin I.n → I.E)) (p : ℕ) : ℕ := rkK (G (p + 1)) - rkK (G p)
def dimB (a : ℕ) (G : ℕ → Submodule (𝓞 I.E) (Fin I.n → I.E)) (q p : ℕ) : ℕ :=
  if q + p = 2 * a then rho I G p ^ 2 else 2 * rho I G (2 * a - q) * rho I G p
def lowSet (a : ℕ) (G : ℕ → Submodule (𝓞 I.E) (Fin I.n → I.E)) (de : ℝ) :
    Set (Matrix (Fin I.n) (Fin I.n) I.E) :=
  {γ | Formalism.UG.cT (starRingEnd I.E) γ * I.J * γ = I.J ∧
    (∀ p ≤ 2 * a, ∀ y ∈ G (p + 1), (γ - 1) *ᵥ y ∈ G p) ∧ ∀ w, ‖op I x w (γ - 1)‖ ≤ de}
end GlobalTheory.NearCount


