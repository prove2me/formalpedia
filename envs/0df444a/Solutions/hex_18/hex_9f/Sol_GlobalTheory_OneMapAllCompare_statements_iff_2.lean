-- Prove2me | solution 2 for GlobalTheory.OneMapAllCompare.statements_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:07:10.934747+00:00
-- url     : https://prove2.me/submissions/c1b31b50-579b-471a-b8e0-af9e824e3289

import Mathlib
import Definitions.hex_3a.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapEq
import Definitions.hex_be.hex_e9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IotaEmbeddingColumns
import Definitions.hex_7d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapAllComparison
import Theorems.hex_f5.hex_70.Thm_GlobalTheory_OneMapAllCompare_rowBase_of
import Theorems.hex_69.hex_64.Thm_GlobalTheory_OneMapAllCompare_rowAll_of_rowR
import Theorems.hex_c3.hex_0f.Thm_GlobalTheory_OneMapAllCompare_rowR_of_rowAll
import Theorems.hex_24.hex_ae.Thm_GlobalTheory_OneMapAllCompare_oneMapAll_of_rowR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.OneMapAllCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.FWT Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F)
  (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec)
variable (O : ∀ i, OMDat T.toCore R i Unit (fun _ => A.μ0)) (ph : Fin D.R.m → ℂ)
variable {T R κ v₀ O ph}
namespace GlobalTheory.OneMapAllCompare
theorem _root_.solution {F : Face D A} (hT : IotaEmbeddingColumns.Ties T R κ v₀ F) (hN : IotaEmbeddingColumns.BaseNonzero T R v₀)
    (hp : ∀ i, OMPins T R κ v₀ O i) (ht : ∀ i, PhaseTie T R κ v₀ O ph i) (hL : ∀ i, LevUnique T R i)
    (hS : ∀ i t, ScalarExtends T R i t) :
    (∀ i, OneMapRowR T R κ v₀ O ph i) ↔ (∀ i, OneMapRow0 T R κ v₀ O i) ∧ IotaEmbeddingColumns.OneMapAll T R κ v₀ F ph ∧
      (IotaEmbeddingColumns.PlaceGuard T R → IotaEmbeddingColumns.ConstTie T R κ v₀) :=
  ⟨fun h => ⟨fun i => (h i).1, oneMapAll_of_rowR F hS h, fun hg i hV _ => ⟨ph i, rowAll_of_rowR hV (hS i) (h i) hg⟩⟩,
    fun ⟨h0, h, hc⟩ i => rowR_of_rowAll (O i).hV (hp i) (ht i) (hL i) (h0 i) fun hg =>
      h hT (hc hg) (fun j hV _ => rowBase_of hV (hp j) (ht j) (h0 j) (hS j _)) hN hg i _⟩
end GlobalTheory.OneMapAllCompare
