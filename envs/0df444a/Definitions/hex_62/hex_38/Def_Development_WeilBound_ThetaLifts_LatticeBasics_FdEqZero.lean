-- Prove2me | Definitions.hex_62.hex_38.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FdEqZero
-- name    : Development_WeilBound_ThetaLifts_LatticeBasics_FdEqZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T11:58:45.343253+00:00
-- url     : https://prove2.me/theorems/62381d9c-8aec-546d-98e0-ad8b26e96467
-- title:
--   Fd Eq Zero
-- statement:
--   Definitions and structural lemmas for Fd Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/FdEqZero.lean

import Definitions.hex_c2.hex_bf.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsStable
import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
variable (σ) in

structure Cpt (J : Matrix (Fin n) (Fin n) E) : Prop where
  lc : LocallyCompactSpace (UA σ J)
  sc : SecondCountableTopology (UA σ J)
  t2 : T2Space (UA σ J)
  cnt : Countable (ratU σ J)
  cov : ∃ Ω : Set (UA σ J), IsCompact Ω ∧ ∀ g, ∃ γ ∈ ratU σ J, γ * g ∈ Ω
  hgt : ∃ C : ℝ≥0, ∀ g : UA σ J, qht g ≤ C
  ex : ∃ (μ : Measure (UA σ J)) (D : Set (UA σ J)), μ.IsHaarMeasure ∧ IsFundamentalDomain (ratU σ J) D μ
  fin : ∀ (μ : Measure (UA σ J)) (D : Set (UA σ J)), μ.IsHaarMeasure → IsFundamentalDomain (ratU σ J) D μ → μ D < ⊤
  right : ∀ μ : Measure (UA σ J), μ.IsHaarMeasure → μ.IsMulRightInvariant
def CptAll : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n : ℕ) (Y : Spc F E n) (r s : ℕ), B.IsGood σ → (Y.IsHerm σ B r s ∨ Y.IsSkew σ B r s) → min r s = 0 → Cpt σ Y.J
section Gen
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [μ.IsHaarMeasure] {Γ : Subgroup G} [Countable Γ] {D : Set G}
end Gen
variable {J : Matrix (Fin n) (Fin n) E}
instance borelUA : BorelSpace (UA σ J) := ⟨rfl⟩
instance topUA : IsTopologicalGroup (UA σ J) :=
  haveI : IsTopologicalRing (AE F E) := IsModuleTopology.isTopologicalRing (AF F) _
  Subgroup.instIsTopologicalGroupSubtypeMem _
end GlobalTheory.ThK.Dbl
end


