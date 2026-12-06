-- Prove2me | solution 2 for GlobalTheory.OneMapAllCompare.equivAt_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:48:17.661555+00:00
-- url     : https://prove2.me/submissions/feed169e-f968-47ad-947d-cd94945f32e0

import Mathlib
import Definitions.hex_3a.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapEq
import Definitions.hex_be.hex_e9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IotaEmbeddingColumns
import Definitions.hex_7d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapAllComparison
import Theorems.hex_a2.hex_29.Thm_GlobalTheory_OneMapAllCompare_actLev_congr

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
variable {T R}
namespace GlobalTheory.OneMapAllCompare
theorem _root_.solution {i : Fin D.R.m} {Tp Tp' : Type} {tup : Tp → T0} {tup' : Tp' → T0} (O : OMDat T.toCore R i Tp tup)
    (O' : OMDat T.toCore R i Tp' tup') (hA : T.Q.l.A = 1)
    (h : ∀ g a, O.lev g a - O'.lev g a ∈ T.Q.l.Mb • (⊤ : Submodule (𝓞 D.host.E) (T.Q.Dw ((i : ℕ) + 1)).La))
    (cc : (T.U ((i : ℕ) + 1) T.toCore.σ₀).Comp → ℂ) : O.EquivAt (κ i) cc ↔ O'.EquivAt (κ i) cc := by
  have e : actLev (Xo := T.Q.Xo ((i : ℕ) + 1)) T.Q.c O.lev2 = actLev T.Q.c O'.lev2 := actLev_congr _ hA h
  unfold OMDat.EquivAt
  rw [e]
  exact Iff.rfl
end GlobalTheory.OneMapAllCompare
