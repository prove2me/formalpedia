-- Prove2me | Definitions.hex_bf.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalFrameHermitianIdeal
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalFrameHermitianIdeal
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T10:11:51.391736+00:00
-- url     : https://prove2.me/theorems/bfc9d126-587d-50e6-854a-07bd784befa3
-- title:
--   Local Frame Hermitian Ideal
-- statement:
--   Definitions and structural lemmas for Local Frame Hermitian Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LocalFrameHermitianIdeal.lean

import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiagGLConjApply
import Definitions.hex_c9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelPlacesNotIsConjPlaceRealDat
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BSlotD
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NatCastKPZero
import Definitions.hex_f1.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianFormDualFlagEqReducedFrameCoordinatesStatement
import Definitions.hex_58.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemSpanAddSmulLatticeOfFrameCoeffsZmodStatement
import Definitions.hex_49.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueCoordinatesInFrameLinearStabiliserStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
open GlobalTheory.SeeConjGroup Formalism.L2.SG.HidaSetting
open scoped Matrix
noncomputable section
namespace GlobalTheory.SeeConjGroup.Bwd
open Formalism.L2.SG.Pf.BunEx.Unip Formalism.L2.SG.Pf.unitaryCongruence
section Flag
variable {M : Type} [Zero M] {ρ k n : ℕ} (e f : Fin ρ → M) (b : Fin k → M) (z : M)
end Flag
section ZA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def ZAt (PP : Pl E) (c : E ⊗[F] Formalism.L2.Herm.Af F) : Prop :=
  ∀ h : c ∈ Formalism.L2.Herm.intAf F E, resS F PP ⟨c, h⟩ = 0
end ZA
section Table
variable {M : Type} [Zero M] [Neg M] {ρ k : ℕ}
def Tab (P : M → M → Prop) (e f : Fin ρ → M) (b bd : Fin k → M) (z : M) : Prop :=
  (∀ a c, a.1 ≤ c.1 → P (f c) (e a) ∧ P (e a) (f c)) ∧ (∀ a c, P (e a) (e c)) ∧ (∀ a, P z (e a) ∧ P (e a) z) ∧
    (∀ a i, P (bd i) (e a) ∧ P (e a) (bd i)) ∧ (∀ a i, P (b i) (e a) ∧ P (e a) (b i)) ∧ P z z ∧
    (∀ i, P (bd i) z ∧ P z (bd i)) ∧ (∀ i, P (b i) z ∧ P z (b i)) ∧
    (∀ i j, i.1 ≤ j.1 → P (bd j) (b i) ∧ P (b i) (bd j)) ∧ ∀ i j, P (b i) (b j)
end Table
section Gen
variable {I : AutInst} {g : ℕ} {r k : ℕ} {e0 f0 : Fin r → VA I} {z0 : VA I} {bw bwd : Fin k → VA I}
  {ew : I.E ⊗[I.F] Af I.F}
end Gen
def ZD (D : D7) (PP : Pl D.host.E) (c : EAf D) : Prop := ZAt (F := D.host.F) PP c
variable {D : D7}
section Loc
variable {g : ℕ} {e0 f0 : Fin D.R.rS → VA (II D)} {z0 : VA (II D)} {bw bwd : Fin D.R.k → VA (II D)} {ew : EAf D}
  {β : GL (Fin (Yc D 0).rank) (EAf D)} {PP : Pl D.host.E} {w : Bool}
end Loc
end GlobalTheory.SeeConjGroup.Bwd


