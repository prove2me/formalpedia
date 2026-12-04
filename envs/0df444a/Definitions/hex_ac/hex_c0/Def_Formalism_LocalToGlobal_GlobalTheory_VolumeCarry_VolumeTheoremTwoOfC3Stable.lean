-- Prove2me | Definitions.hex_ac.hex_c0.Def_Formalism_LocalToGlobal_GlobalTheory_VolumeCarry_VolumeTheoremTwoOfC3Stable
-- name    : Formalism_LocalToGlobal_GlobalTheory_VolumeCarry_VolumeTheoremTwoOfC3Stable
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T16:28:54.201266+00:00
-- url     : https://prove2.me/theorems/acc096a3-8ac0-5176-9599-987b799d5204
-- title:
--   Volume Theorem Two Of C3 Stable
-- statement:
--   Definitions and structural lemmas for Volume Theorem Two Of C3 Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/VolumeCarry/VolumeTheoremTwoOfC3Stable.lean

import Definitions.hex_08.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_MassRatioUnfoldedOfTheoremTwo
import Definitions.hex_03.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PNamed
import Definitions.hex_7a.hex_8d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramFibrationFormulas_SiegelWeilFiniteVolumeCase
import Definitions.hex_90.hex_08.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassRatioBoundPower
import Definitions.hex_8a.hex_2d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LocalCountingBounds
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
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
namespace Formalism.L2.GlobalTheoryTheory.VolumeCarry
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def crd1 (D : D7) (W : HSpace D.host.E) (x : W.V) : Fin 1 → Fin W.rank → D.host.E :=
  fun _ => ⇑(W.frame.repr x)
section Gen
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) (M : ℕ) (J : Matrix (Fin M) (Fin M) E)
def TransAt (x : Fin 1 → Fin M → E) (β : F) : Prop :=
  ∀ y : Fin 1 → Fin M → AF F ⊗[F] E, qR (AF F) σ J (y 0) = algebraMap F (AF F) β →
    ∃ g : HA (AF F) σ J, g • ratTup (F := F) (AF F) x = y
end Gen
def TransA (D : D7) : Prop :=
  ∀ (W : HSpace D.host.E), W.SigOK → ∀ (x : W.V) (β : D.host.F), β ≠ 0 →
    W.hT x x = algebraMap D.host.F D.host.E β →
    TransAt D.host.F D.host.E D.sp.cm.sig W.rank W.gram (crd1 D W x) β
def StabVol (D : D7) : Prop :=
  ∀ (W : HSpace D.host.E) (P Q : ℕ), W.SigOK → (∀ τ, W.sig τ = (P, Q)) → 3 ≤ W.rank →
    ∀ s : Bool, (if s then 1 ≤ P else 1 ≤ Q) →
    ∀ x : W.V, W.hT x x = (if s then 1 else -1) →
    ∀ (W' : HSpace D.host.E) (ι : W'.V →ₗ[D.host.E] W.V),
      HSpace.IsIsomEmb W' W ι → LinearMap.range ι = LinearMap.ker (W.hT x) → W'.SigOK →
      (∀ τ, W'.sig τ = (if s then (P - 1, Q) else (P, Q - 1))) →
    ∀ ψ : AddChar (AF D.host.F) ℂ, IsCharAF D.host.F ψ →
    ∀ μ : Measure (HA (AF D.host.F) D.sp.cm.sig W.gram), IsVolMeas D W P Q μ →
    ∀ ν : Measure (Fin 1 → Fin W.rank → AF D.host.F ⊗[D.host.F] D.host.E),
      IsDxDq D.host.F D.host.E D.sp.cm.sig W.rank W.gram ψ (if s then 1 else -1) ν →
    ∀ μ'' : Measure (Hstab (AF D.host.F) D.sp.cm.sig W.gram (crd1 D W x)), μ''.IsHaarMeasure →
      Carries D.host.F D.host.E D.sp.cm.sig W.rank W.gram (crd1 D W x) μ μ'' ν →
    ∀ 𝓕'' : Set (Hstab (AF D.host.F) D.sp.cm.sig W.gram (crd1 D W x)),
      IsFundamentalDomain (HstabFin (AF D.host.F) D.sp.cm.sig W.gram (crd1 D W x)) 𝓕'' μ'' →
    ∀ (μ' : Measure (HA (AF D.host.F) D.sp.cm.sig W'.gram)) (𝓕' : Set (HA (AF D.host.F) D.sp.cm.sig W'.gram)),
      IsVolMeas D W' (if s then P - 1 else P) (if s then Q else Q - 1) μ' →
      IsFundamentalDomain (HFinIn (AF D.host.F) D.sp.cm.sig W'.gram) 𝓕' μ' →
      μ'' 𝓕'' = ENNReal.ofReal (Formalism.HermitianLatticesTheory.massRatioRightSide D.host.E W.rank) * μ' 𝓕'
end Formalism.L2.GlobalTheoryTheory.VolumeCarry
end


