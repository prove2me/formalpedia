-- Prove2me | Definitions.hex_4c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NcardGluedMiddleLatticesEqPowPrimeSubOne
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_NcardGluedMiddleLatticesEqPowPrimeSubOne
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T18:24:18.656254+00:00
-- url     : https://prove2.me/theorems/4c46b003-aa4e-5529-a3aa-42091725a5f1
-- title:
--   Ncard Glued Middle Lattices Eq Pow Prime Sub One
-- statement:
--   Definitions and structural lemmas for Ncard Glued Middle Lattices Eq Pow Prime Sub One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NcardGluedMiddleLatticesEqPowPrimeSubOne.lean

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_31.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CyclicDiscriminantLatticesFormOneGenus
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_4e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsForallHomEq
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LoopC.GlueCount
open Formalism.HermitianLatticesTheory GlobalTheory.Mass.RowPerp
section General
variable {K V W : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [AddCommGroup W] [Module K W] [Module (𝓞 K) W]
  [IsScalarTower (𝓞 K) K W]
def glue (ι : W →ₗ[K] V) (z : V) (T : ℕ) (L : Submodule (𝓞 K) W) (y : W) : Submodule (𝓞 K) V :=
  L.map (ι.restrictScalars (𝓞 K)) ⊔ Submodule.span (𝓞 K) {ι y - (T : K)⁻¹ • z}
def glued (h : V →ₗ⋆[K] V →ₗ[K] K) (ι : W →ₗ[K] V) (z : V) (B : Submodule K V) (L : Submodule (𝓞 K) W) :
    Set (Submodule (𝓞 K) V) :=
  {M | M.FG ∧ Submodule.span K (M : Set V) = B ∧
    dual h M ⊓ (Submodule.span K (M : Set V)).restrictScalars (𝓞 K) = M ∧ z ∈ M ∧
    (∀ c : K, c • z ∈ M → ∃ o : 𝓞 K, (o : K) = c) ∧ M.comap (ι.restrictScalars (𝓞 K)) = L}
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {h0 : W →ₗ⋆[K] W →ₗ[K] K} {ι : W →ₗ[K] V} {z : V} {T : ℕ}
  {B : Submodule K V} {L : Submodule (𝓞 K) W}
end General
variable (D : D7)
end GlobalTheory.LoopC.GlueCount
end


