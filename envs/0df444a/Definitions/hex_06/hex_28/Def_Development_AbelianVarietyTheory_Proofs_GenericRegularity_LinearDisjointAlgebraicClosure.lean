-- Prove2me | Definitions.hex_06.hex_28.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LinearDisjointAlgebraicClosure
-- name    : Development_AbelianVarietyTheory_Proofs_GenericRegularity_LinearDisjointAlgebraicClosure
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:27:01.45201+00:00
-- url     : https://prove2.me/theorems/062800a6-2b9e-54e1-bd38-ff0b079430ab
-- title:
--   Linear Disjoint Algebraic Closure
-- statement:
--   Definitions and structural lemmas for Linear Disjoint Algebraic Closure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/LinearDisjointAlgebraicClosure.lean

import Mathlib
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_ad.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompOrd
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_33.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsOpenSameModel
import Definitions.hex_8a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteImageOfLocallyConstantOnHolomorphicFamilie
import Definitions.hex_9a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsFiniteExtGeomIntegralLocalization
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GeomConn
section Algebra
open scoped TensorProduct IntermediateField
open Topology Filter
end Algebra
open NumberField Topology Filter ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.Reg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
def ReadOn (U : Formalism.L2.PjFree.Unf Xo c σ r) {A : Type} [CommRing A] [Algebra c.F A] (yA : FrPt Xo c A)
    (f : A → ℂ) (k : U.Comp) : Prop :=
  ∃ (ψ : A →ₐ[c.F] CAt σ) (z : FrPt Xo c (CAt σ)) (x : (U.X k).dom) (t : Ix Dw → (CAt σ)ˣ),
    (∀ a, Formalism.L2.PjFree.toC (ψ a) = f a) ∧ FrMap ψ yA z ∧ FrBor t (U.un k x) z
end GlobalTheory.GeomConn


