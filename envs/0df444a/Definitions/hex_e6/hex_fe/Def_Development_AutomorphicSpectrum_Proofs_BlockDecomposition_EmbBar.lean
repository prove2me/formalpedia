-- Prove2me | Definitions.hex_e6.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EmbBar
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EmbBar
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T18:29:51.261515+00:00
-- url     : https://prove2.me/theorems/e6fe81ea-0bbc-5472-b2e5-f2d6292662d5
-- title:
--   Emb Bar
-- statement:
--   Definitions and structural lemmas for Emb Bar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EmbBar.lean

import Mathlib
import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Definitions.hex_ef.hex_5f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldC
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.CompanionTheory.GodementH
section Defs
variable (F : Type) [Field F] [NumberField F] (E : Type) [Field E] [NumberField E] [Algebra F E]
def embBar (v : Pl F) : E →ₐ[F] FvBar F v := IsAlgClosed.lift
variable {F E} {J : Type} [Fintype J]
def supBar (v : Pl F) (τ : E →ₐ[F] FvBar F v) (u : J → E) : ℝ≥0 :=
  Finset.univ.sup fun f => absBar F v (τ (u f))
def locFin (σ : E →ₐ[F] E) (v : Pl F) (u : J → E) : ℝ≥0 :=
  supBar v (embBar F E v) u * supBar v ((embBar F E v).comp σ) u
open Classical in

def locInf (w : InfinitePlace F) (u : J → E) : ℝ≥0 :=
  (Finset.univ.sup fun p : EmbOver E w × J => ‖p.1.1 (u p.2)‖₊) ^ 2
def vecHt (σ : E →ₐ[F] E) (u : J → E) : ℝ≥0 := (∏ w : InfinitePlace F, locInf w u) * ∏ᶠ v, locFin σ v u
end Defs
section Minors
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
def mnr (M : Matrix ι (Fin n) R) (f : Fin n → ι) : R := (M.submatrix f id).det
end Minors
end GlobalTheory.CompanionTheory.GodementH
end


