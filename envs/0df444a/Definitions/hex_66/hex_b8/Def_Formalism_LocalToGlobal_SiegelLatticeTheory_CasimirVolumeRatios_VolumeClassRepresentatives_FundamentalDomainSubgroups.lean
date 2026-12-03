-- Prove2me | Definitions.hex_66.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_FundamentalDomainSubgroups
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_FundamentalDomainSubgroups
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T09:00:56.938533+00:00
-- url     : https://prove2.me/theorems/66b80ede-de48-53db-b075-7da2b4ef8036
-- title:
--   Fundamental Domain Subgroups
-- statement:
--   Definitions and structural lemmas for Fundamental Domain Subgroups, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirVolumeRatios/VolumeClassRepresentatives/FundamentalDomainSubgroups.lean

import Mathlib
import Definitions.hex_48.hex_0f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GaugeVolumeBound
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Formalism.MainNotions.FundamentalDomainUnfolding
namespace Formalism.L2.S.S7.FundamentalDomainSubgroups
variable (I : AutInst)
def kSub : Subgroup I.Gf := (Formalism.UG.stabGL I.Lf).comap (Formalism.UG.UPts I.cm.sig I.J (Af I.F)).subtype
def gamSub (y : I.Gf) : Subgroup I.GA where
  carrier := GamY I y
  one_mem' := ⟨(Formalism.MainNotions.LeviCoordinates.rr_GF I).one_mem, by
    show y⁻¹ * 1 * y ∈ I.Kset
    rw [mul_one, inv_mul_cancel]
    exact (kSub I).one_mem⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨(Formalism.MainNotions.LeviCoordinates.rr_GF I).mul_mem ha hb, ?_⟩
    have e : y⁻¹ * (a * b).2 * y = (y⁻¹ * a.2 * y) * (y⁻¹ * b.2 * y) := by
      rw [Prod.snd_mul]; group
    rw [e]
    exact (kSub I).mul_mem ha' hb'
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨(Formalism.MainNotions.LeviCoordinates.rr_GF I).inv_mem ha, ?_⟩
    have e : y⁻¹ * a⁻¹.2 * y = (y⁻¹ * a.2 * y)⁻¹ := by
      rw [Prod.snd_inv]; group
    rw [e]
    exact (kSub I).inv_mem ha'
def gamInf (y : I.Gf) : Subgroup I.Ginf := (gamSub I y).map (MonoidHom.fst I.Ginf I.Gf)
end Formalism.L2.S.S7.FundamentalDomainSubgroups


