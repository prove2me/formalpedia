-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.InertLocalIndices.hasResC_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:20:14.278337+00:00
-- url     : https://prove2.me/submissions/84748f2a-71ec-470f-8a8c-68dc744a7846

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_9f.hex_1d.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InertLocalIndices
import Theorems.hex_a4.hex_d7.Thm_Formalism_L2_Col_map_heckePolyOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH IsDedekindDomain NumberField Polynomial
open Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.InertLocalIndices
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.IndefiniteRowSideFullHecke.InertLocalIndices
theorem _root_.solution (p : Pl0 → D.what₂.LL[X]) (x : A.ok A.μ0 × ℕ → D.what₂.LL) :
    HasResC A p (fun i => D.what₂.embLL (x i)) ↔ (A.fam.R A.μ0).HasRes p x := by
  refine forall_congr' fun P => ?_
  have h : Col.heckePoly (A.fam.R A.μ0).n (A.fam.R A.μ0).q (fun i => D.what₂.embLL (x i)) P =
      (Col.heckePoly (A.fam.R A.μ0).n (A.fam.R A.μ0).q x P).map D.what₂.embLL := by
    unfold Col.heckePoly
    rw [Col.map_heckePolyOf]
  exact (Eq.congr h rfl).trans (Polynomial.map_injective _ D.what₂.embLL.injective).eq_iff
end GlobalTheory.IndefiniteRowSideFullHecke.InertLocalIndices
