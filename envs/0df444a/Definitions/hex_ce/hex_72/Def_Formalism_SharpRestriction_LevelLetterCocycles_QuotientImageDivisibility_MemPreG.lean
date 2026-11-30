-- Prove2me | Definitions.hex_ce.hex_72.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemPreG
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemPreG
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T10:51:11.807771+00:00
-- url     : https://prove2.me/theorems/ce72e21c-7624-5d8c-b9fd-642e61a61c4c
-- title:
--   Mem Pre G
-- statement:
--   Definitions and structural lemmas for Mem Pre G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/MemPreG.lean

import Definitions.hex_a4.hex_02.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LevNOsmul
import Definitions.hex_ec.hex_b7.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_FrobeniusSqComparisonLetter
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
section Pre
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
def preG (i : ZMod n) {U : Type} [AddCommGroup U] [Module LL U]
    (G : (T.V ⊗[Qp] B) →ₗ[LL] U) (Z : Submodule LL U) :
    Submodule O ↥(Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T i) where
  carrier := {x | G (Formalism.MainNotions.ArcLiftingSetup.cmpD W T (x : W.DD T)) ∈ Z}
  add_mem' := fun {a b} ha hb => by
    show G (Formalism.MainNotions.ArcLiftingSetup.cmpD W T ((a : W.DD T) + b)) ∈ Z
    rw [cmpD_add W T (NDl_N W T a.2) (NDl_N W T b.2), map_add]
    exact Z.add_mem ha hb
  zero_mem' := by
    show G (Formalism.MainNotions.ArcLiftingSetup.cmpD W T 0) ∈ Z
    rw [cmpD_zero W T, map_zero]; exact Z.zero_mem
  smul_mem' := fun o x hx => by
    show G (Formalism.MainNotions.ArcLiftingSetup.cmpD W T (o • (x : W.DD T))) ∈ Z
    rw [cmpD_osmul W T o (NDl_N W T x.2), map_smul]
    exact Z.smul_mem _ hx
end Pre
section Pass3
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
end Pass3
end Formalism.MainNotions.N.Pv.LocalLengthBound


