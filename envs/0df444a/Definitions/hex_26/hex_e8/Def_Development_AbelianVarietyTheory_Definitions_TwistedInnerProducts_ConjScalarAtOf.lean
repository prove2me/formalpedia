-- Prove2me | Definitions.hex_26.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ConjScalarAtOf
-- name    : Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ConjScalarAtOf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T14:23:05.423195+00:00
-- url     : https://prove2.me/theorems/26e85f7d-3137-5a3a-8be0-cb1f198dbb1e
-- title:
--   Conj Scalar At Of
-- statement:
--   Definitions and structural lemmas for Conj Scalar At Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/ConjScalarAtOf.lean

import Mathlib
import Definitions.hex_9d.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ConjScalarThm
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.ConjScalar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
def ConjScalarAt (R : RealDat D A Ks) : Prop :=
  ∀ gramR c0R c0L, Bridge.FamTie R.B R.pl (R.Sb : Set (Pl D.host.E)) R.Q (labLL D) (fun τ => Bridge.lamRdef (Ptw D) τ)
      (fun i τ => Bridge.lamLdef (Vc D i).rank ((i : ℕ) + 1) τ) gramR c0R c0L →
    ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature.OverK σ →
    ∀ μ' η' c c₁ H j th, GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature.IsConjDatum R i σ (c0L i) μ' η' c c₁ H j th →
    ∀ ev : Pl D.host.E → List ℤ → ℂ, ∃ l : ℝ, ∀ u : H.H, th u ∈ GlobalTheory.LiftLower.partH R i σ ev →
      th (LinearMap.adjoint th (th u)) = (l : ℂ) • th u
end GlobalTheory.ConjScalar
end


