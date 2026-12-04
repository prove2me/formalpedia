-- Prove2me | Definitions.hex_02.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_LiftRowCohT
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_LiftRowCohT
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T18:12:38.757899+00:00
-- url     : https://prove2.me/theorems/028e72e4-7b9e-5d2d-881b-2e188136791a
-- title:
--   Lift Row Coh T
-- statement:
--   Definitions and structural lemmas for Lift Row Coh T, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/LiftRowCohT.lean

import Mathlib
import Definitions.hex_33.hex_35.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_LiftRowCoh
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_e8.hex_78.Thm_P2M_PI_DCRelEquiv_UnitaryGroupMassFormula_gmap_inv__61df5d0413f7
import Theorems.hex_df.hex_59.Thm_P2M_PI_DCRelEquiv_UnitaryGroupMassFormula_gmap_mul__68e6ad09550b
import Theorems.hex_04.hex_7c.Thm_P2M_PI_DCRelEquiv_UnitaryGroupMassFormula_gmap_one__53f5c1665cca
import Theorems.hex_a2.hex_b9.Thm_P2M_PI_UnitaryGroupMassFormula_BetaModX_gmap_mul__e9fd65a91f33
import Theorems.hex_b3.hex_9e.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_isom_app
import Theorems.hex_1d.hex_24.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_mem_orth_iff
import Theorems.hex_cd.hex_bf.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_nlam_inv
import Theorems.hex_9c.hex_4f.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_nlam_maps_X
import Theorems.hex_ec.hex_cf.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_nlam_mul
import Theorems.hex_a9.hex_98.Thm_PI_SRW_mem_orth_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Formalism.L2.SG.Pf.RowForm
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open PI.DCRelEquiv.UnitaryGroupMassFormula (nlam_maps_X nlam_inv nlam_mul mem_orth_iff isom_app gmap_mul' gmap_inv' gmap_one')
namespace LiftRowCohT
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V}
end Gen
section Grel
variable {D : D7} {X : HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
end Grel
end LiftRowCohT
open LiftRowCohT
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
def RatPtNeed : Prop :=
  ∀ n : (VS D).V ≃ₗ[D.host.E] (VS D).V, n ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT → ∃ x : X.B.I.GA, RatLink X x n
def FrameFixNeed : Prop :=
  ∀ (s : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u'))
    (y : Carrier (PD D s.lam (lf D (X.Fu u)) u')) (β : (VS D).V ≃ₗ[D.host.E] (VS D).V),
    Formalism.L2.SG.DataInst.Elig s.toTerm → Gval (lf D (X.Fu u)) y.1 ≠ 0 →
    IsPair s.lam (lf D (X.Fu u)) s.frame y.1 β (gS D) →
    Lat.s0 s.lam (lf D (X.Fu u)) s.frame y.1 β D.R.k = 1 → IsScalar s.lam (lf D (X.Fu u)) s.frame y.1 β →
      ∃ μ : (VS D).V ≃ₗ[D.host.E] (VS D).V, μ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT ∧ Formalism.HermitianLatticesTheory.gmap μ s.lam' = s.lam' ∧
        (∀ x ∈ Xsp (lf D (X.Fu u')), μ x ∈ Xsp (lf D (X.Fu u'))) ∧
        (∀ x ∈ orth (VS D) (Xsp (lf D (X.Fu u'))), μ x - x ∈ Xsp (lf D (X.Fu u'))) ∧
        DCRel s.lam (lf D (X.Fu u)) y.1 (mapLF (β * s.lin * μ) (lf D (X.Fu u')))
end Formalism.L2.SG.Pf.RowForm


