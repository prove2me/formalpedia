-- Prove2me | Definitions.hex_9f.hex_4e.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_PchainDNAlt
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_PchainDNAlt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T10:00:38.245262+00:00
-- url     : https://prove2.me/theorems/9f4e754c-9c95-5239-911f-33f6bf320ef3
-- title:
--   Pchain DNAlt
-- statement:
--   Definitions and structural lemmas for Pchain DNAlt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/PchainDNAlt.lean

import Definitions.hex_21.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_CmpOfMemX
import Definitions.hex_65.hex_b2.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemZeroSubCoe
import Theorems.hex_02.hex_32.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_cmpD_add
import Theorems.hex_a2.hex_7b.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_cmpD_osmul
import Theorems.hex_ef.hex_bd.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_cmpD_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
section Pass
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
def Xd (i : ZMod n) (k : ℕ) : Submodule O (W.DD T) :=
  (Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T i).map (W.π₀ • (LinearMap.id : W.DD T →ₗ[O] W.DD T)) ⊔
    (Formalism.MainNotions.RamifiedCoefficientChains.S9.PhiPullΔ W T i).map
      ((Formalism.MainNotions.LiftingTheory.qp W ^ k) • (LinearMap.id : W.DD T →ₗ[O] W.DD T))
theorem NDl_N {i : ZMod n} {x : W.DD T} (hx : x ∈ Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T i) : x ∈ W.N T := by
  have h : x ∈ W.N T ∧ Formalism.MainNotions.CrystallineLiftingInputs.DL W T i x := hx
  exact h.1
def Kc (i : ZMod n) : Submodule O ↥(Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T i) where
  carrier := {z | Formalism.MainNotions.ArcLiftingSetup.cmpD W T (z : W.DD T) = 0}
  add_mem' := fun {a b} ha hb => by
    show Formalism.MainNotions.ArcLiftingSetup.cmpD W T ((a : W.DD T) + b) = 0
    rw [cmpD_add W T (NDl_N W T a.2) (NDl_N W T b.2)]
    rw [show Formalism.MainNotions.ArcLiftingSetup.cmpD W T (a : W.DD T) = 0 from ha,
      show Formalism.MainNotions.ArcLiftingSetup.cmpD W T (b : W.DD T) = 0 from hb, add_zero]
  zero_mem' := cmpD_zero W T
  smul_mem' := fun o z hz => by
    show Formalism.MainNotions.ArcLiftingSetup.cmpD W T (o • (z : W.DD T)) = 0
    rw [cmpD_osmul W T o (NDl_N W T z.2), show Formalism.MainNotions.ArcLiftingSetup.cmpD W T (z : W.DD T) = 0 from hz,
      smul_zero]
end Pass
end Formalism.MainNotions.N.Pv.LocalLengthBound


