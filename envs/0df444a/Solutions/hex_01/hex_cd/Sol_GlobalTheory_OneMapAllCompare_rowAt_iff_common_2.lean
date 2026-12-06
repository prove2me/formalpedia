-- Prove2me | solution 2 for GlobalTheory.OneMapAllCompare.rowAt_iff_common
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T20:46:32.254183+00:00
-- url     : https://prove2.me/submissions/3b2f3ab1-2664-4bc2-abc0-af48a2af0fed

import Mathlib
import Definitions.hex_3a.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapEq
import Definitions.hex_be.hex_e9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IotaEmbeddingColumns
import Definitions.hex_7d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapAllComparison
import Theorems.hex_69.hex_52.Thm_GlobalTheory_OneMapAllCompare_rowAt_iff
import Theorems.hex_2b.hex_15.Thm_GlobalTheory_OneMapAllCompare_exists_abs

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
namespace GlobalTheory.OneMapAllCompare
theorem _root_.solution (i : Fin D.R.m) (hV : T.V ((i : ℕ) + 1) T.toCore.σ₀ = Wc D i) {Tp : Type} [Nonempty Tp] (tup : Tp → T0)
    (hS : ∀ t, ScalarExtends T R i (tup t)) (cc : (T.U ((i : ℕ) + 1) T.toCore.σ₀).Comp → ℂ) (ph : ℂ) :
    IotaEmbeddingColumns.RowAt T R κ v₀ i hV tup cc ph ↔ ∃ O : OMDat T.toCore R i Tp tup, Common κ v₀ O cc ph :=
  (rowAt_iff T R κ v₀ i hV tup cc ph).trans ⟨fun ⟨O, h, _⟩ => ⟨O, h⟩, fun ⟨O, h⟩ => exists_abs κ v₀ hS O h⟩
end GlobalTheory.OneMapAllCompare
