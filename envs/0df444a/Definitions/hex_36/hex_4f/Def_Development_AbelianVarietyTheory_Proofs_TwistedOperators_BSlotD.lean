-- Prove2me | Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BSlotD
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_BSlotD
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T03:17:38.590087+00:00
-- url     : https://prove2.me/theorems/364f4726-553a-5f93-9e37-8d60fd6a7a1f
-- title:
--   BSlot D
-- statement:
--   Definitions and structural lemmas for BSlot D, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BSlotD.lean

import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiagGLConjApply
import Definitions.hex_c9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelPlacesNotIsConjPlaceRealDat
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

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
noncomputable section
namespace GlobalTheory.SeeConjGroup
open Classical Formalism.L2.SG.HidaSetting
abbrev II (D : D7) : AutInst := Formalism.L2.SG.InstExistsPf.instOf D
section Red
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
def redV (β : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (PP : Pl E) (v : Fin n → E ⊗[F] Formalism.L2.Herm.Af F) : Fin n → kP PP :=
  fun i => if h : ((β⁻¹ : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) : Matrix (Fin n) (Fin n) _).mulVec v i ∈
      Formalism.L2.Herm.intAf F E then resS F PP ⟨_, h⟩ else 0
end Red
def basisOrRevDual {M : Type} {k : ℕ} (w : Bool) (b bd : Fin k → M) : Fin k → M := if w then b else fun i => bd (Fin.rev i)
def dualOrRevBasis {M : Type} {k : ℕ} (w : Bool) (b bd : Fin k → M) : Fin k → M := if w then bd else fun i => b (Fin.rev i)
def LocAt {D : D7} (g : ℕ) (e0 f0 : Fin D.R.rS → VA (II D)) (z0 : VA (II D)) (bw bwd : Fin D.R.k → VA (II D))
    (ew : EAf D) (β : GL (Fin (Yc D 0).rank) (EAf D)) (PP : Pl D.host.E) (w : Bool) : Prop :=
  ((g : 𝓞 D.host.E) ∈ PP.asIdeal) ∧
    (∀ h1 : ew ∈ Formalism.L2.Herm.intAf D.host.F D.host.E, resS D.host.F PP ⟨ew, h1⟩ = if w then 1 else 0) ∧
    (∀ h1 : sigA (II D) ew ∈ Formalism.L2.Herm.intAf D.host.F D.host.E,
      resS D.host.F PP ⟨sigA (II D) ew, h1⟩ = if w then 0 else 1) ∧
    RedIs β PP (flagV D.R.rS D.R.k (Yc D 0).rank e0 f0 (basisOrRevDual w bw bwd) z0)
end GlobalTheory.SeeConjGroup


