-- Prove2me | Definitions.hex_8d.hex_ea.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_UnitaryDensity_EqTopOfLines
-- name    : Development_WeilBound_CoreStatements_AbelianHeightsDuality_UnitaryDensity_EqTopOfLines
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T20:48:15.312439+00:00
-- url     : https://prove2.me/theorems/8dea0b32-eb11-5311-969b-d5d062e00684
-- title:
--   Eq Top Of Lines
-- statement:
--   Definitions and structural lemmas for Eq Top Of Lines, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/UnitaryDensity/EqTopOfLines.lean

import Definitions.hex_76.hex_7c.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_UnitaryDensity_Cayley
import Definitions.hex_1e.hex_6e.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ConstOfGood
import Definitions.hex_6f.hex_26.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_UniqPlugPl
import Definitions.hex_b7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryMatrixEqProdQuasiReflectionsStatement
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.SA
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
def cutM (a : AF F) (M : Matrix (Fin n) (Fin n) (AE F E)) : Matrix (Fin n) (Fin n) (AE F E) := 1 + a • (M - 1)
def HasLines (L : Subgroup (UA σ J)) : Prop :=
  ∀ R : Matrix (Fin n) (Fin n) E, R * R = R → Rᵀ * J = J * R.map σ → ∀ z : normOne (cA σ),
    ∃ u ∈ L, mat u = 1 + (((z.1 : (AE F E)ˣ) : AE F E) - 1) • incM F R
end PositivityTheory.SA
end


