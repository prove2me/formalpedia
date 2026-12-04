-- Prove2me | Definitions.hex_6b.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcValVolOrdA
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcValVolOrdA
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T11:57:29.64593+00:00
-- url     : https://prove2.me/theorems/6b9b5af5-b5a2-58b6-a85c-d4be3bf8eb42
-- title:
--   Nc Val Vol Ord A
-- statement:
--   Definitions and structural lemmas for Nc Val Vol Ord A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcValVolOrdA.lean

import Mathlib
import Definitions.hex_48.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DiffProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.SG.Pf.NcVal
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
  Formalism.L2.SG.LocVol Formalism.L2.SG.MassDataConc Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
  NumberField IsDedekindDomain
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def BoxScaleL : Prop :=
  ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (v : HeightOneSpectrum (𝓞 F)) (ι : Type) [Fintype ι], Module.finrank F E = 2 →
    ∀ (μ : Measure (ι → Fv F v ⊗[F] E)) [μ.IsAddHaarMeasure] (x : ι → Fv F v), (∀ i, x i ≠ 0) →
      (μ (Set.univ.pi fun i => {c | sc (E := E) v (x i) * c ∈ OEv (E := E) v})).toReal =
        (μ (Set.univ.pi fun _ : ι => OEv (E := E) v)).toReal * ∏ i, (absV v (x i) ^ 2)⁻¹
def SdFromAnn : Prop :=
  ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (ψ : AddChar (AF F) ℂ) (v : HeightOneSpectrum (𝓞 F)) (d : Fv F v), IsCharAF F ψ →
    Module.finrank F E = 2 → d ≠ 0 →
    (∀ y : Fv F v ⊗[F] E,
      (∀ x ∈ OEv (E := E) v, psiV F ψ v (Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (x * y)) = 1) ↔
        sc (E := E) v d * y ∈ OEv (E := E) v) →
    ∀ (ι : Type) [Fintype ι], (sdE (E := E) ψ v ι).IsAddHaarMeasure ∧ SFinite (sdE (E := E) ψ v ι) ∧
      (sdE (E := E) ψ v ι (Set.univ.pi fun _ : ι => OEv (E := E) v)).toReal = absV v d ^ Fintype.card ι
section Loc
variable {D : D7} (X : HidaSetting D) (u u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ)
def SdNormDV : Prop :=
  ∀ v : PlX X, ¬ TypAt X v → ∀ (ι : Type) [Fintype ι],
    (sdE (E := X.B.I.E) ψ v ι).IsAddHaarMeasure ∧ SFinite (sdE (E := X.B.I.E) ψ v ι) ∧
      (sdE (E := X.B.I.E) ψ v ι (Set.univ.pi fun _ : ι => OEv (E := X.B.I.E) v)).toReal =
        absV v (dV v) ^ Fintype.card ι
end Loc
namespace VolOrdW
section AbsV
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
end AbsV
section Real
end Real
end VolOrdW
end Formalism.L2.SG.Pf.NcVal


