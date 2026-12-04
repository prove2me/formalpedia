-- Prove2me | Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitInclMemExtSubIff
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitInclMemExtSubIff
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T12:42:49.599843+00:00
-- url     : https://prove2.me/theorems/7c08bd97-25b1-58f8-b7ee-4a70d019bc16
-- title:
--   Split Incl Mem Ext Sub Iff
-- statement:
--   Definitions and structural lemmas for Split Incl Mem Ext Sub Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitInclMemExtSubIff.lean

import Mathlib
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_de.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TotallyIsotropicDimBoundsOddRank
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SplitFlag
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions GlobalTheory.AdelicU GlobalTheory.Cusp
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp extSub coordR act)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {V : Formalism.BasicNotions.HSpace E} {v : HeightOneSpectrum (𝓞 F)}
def wPart (τ : E →ₐ[F] Fv F v) (W : Submodule E V.V) : Submodule (Fv F v) (Fin V.rank → Fv F v) where
  carrier := splitVec τ '' (extSub (F := F) V (Fv F v) W : Set (Fin V.rank → Fv F v ⊗[F] E))
  zero_mem' := ⟨0, zero_mem _, funext fun _ => map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
    exact ⟨y + z, add_mem hy hz, splitVec_add τ y z⟩
  smul_mem' := by
    rintro c _ ⟨y, hy, rfl⟩
    refine ⟨algebraMap (Fv F v) (Fv F v ⊗[F] E) c • y, Submodule.smul_mem _ _ hy, ?_⟩
    rw [splitVec_smul, AlgHom.commutes]
    rfl
section Perp
end Perp
section Split
variable (hc : CMData F E) (h : IsCMExt F E hc.sig) (τ : E →ₐ[F] Fv F v)
end Split
section Dual
variable (hc : CMData F E) (h : IsCMExt F E hc.sig) (hJ : IsHermND hc.sig V.gram) (τ : E →ₐ[F] Fv F v)
end Dual
section Chain
def flagChain (𝔉 : IsoFlag V) (τ : E →ₐ[F] Fv F v) (j : Fin (2 * 𝔉.k + 2)) :
    Submodule (Fv F v) (Fin V.rank → Fv F v) :=
  if hj : (j : ℕ) ≤ 𝔉.k then wPart τ (𝔉.X ⟨j, by omega⟩)
  else wPart τ (perp V (𝔉.X ⟨2 * 𝔉.k + 1 - j, by omega⟩))
variable (𝔉 : IsoFlag V) (τ : E →ₐ[F] Fv F v)
end Chain
end GlobalTheory.SplitFlag


