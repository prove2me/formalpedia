-- Prove2me | Definitions.hex_f1.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReFrameIffReframeIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReFrameIffReframeIntegral
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:41:05.362235+00:00
-- url     : https://prove2.me/theorems/f1332117-9749-5fbf-969b-7d07bb91aa65
-- title:
--   Re Frame Iff Reframe Integral
-- statement:
--   Definitions and structural lemmas for Re Frame Iff Reframe Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ReFrameIffReframeIntegral.lean

import Mathlib
import Definitions.hex_9d.hex_24.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProofFree
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_d7.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPfA
import Definitions.hex_fd.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneralizedScalarsNumberField
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace GlobalTheory.ReframeClauses
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open IsDedekindDomain
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.GeneralizedScalarsNumberField
open Formalism.L2.PjFree (FrBaseChg ReFrame XoNumPt TanLin SClause IntRebase)
section Dual
variable {R R' : Type} [CommRing R] [CommRing R']
end Dual
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
section Comb
variable {S S' : Type} [CommRing S] [CommRing S']
end Comb
section Gen
variable {S : Type} [CommRing S] [Algebra c.F S]
end Gen
variable (Xo c)
def LieRebase : Prop :=
  ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (M : ∀ τ : E →+* ℂ, GL (Fin (Dw.mult τ)) T.V),
    letI := io.toAlgebra
    ∃ y' : IntFr Xo c T io, y'.1.x = y.1.x ∧ ∀ τ : E →+* ℂ,
      LieChange τ ((M τ : Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) T.V).map (algebraMap T.V T.Fr)) y.1 y'.1
def IntFrLieGL : Prop :=
  ∀ (T : CDVR) (io : c.F →+* T.Fr) (y y' : IntFr Xo c T io),
    letI := io.toAlgebra
    y'.1.x = y.1.x → ∀ τ : E →+* ℂ, ∃ M : GL (Fin (Dw.mult τ)) T.V,
      LieChange τ ((M : Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) T.V).map (algebraMap T.V T.Fr)) y.1 y'.1
variable {Xo c}
end GlobalTheory.ReframeClauses


