-- Prove2me | Definitions.hex_af.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistLattice
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistLattice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:55:22.638579+00:00
-- url     : https://prove2.me/theorems/af936e8c-06d8-51ed-b133-d743fb0136c6
-- title:
--   Twist Lattice
-- statement:
--   Definitions and structural lemmas for Twist Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistLattice.lean

import Mathlib
import Definitions.hex_db.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemPass
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTrSelf
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_0e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeDecompositionOfIdeleApprox
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_ce.hex_f3.Thm_GlobalTheory_ZJ_GenericInv_one_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.HilbFam GlobalTheory.WpFam GlobalTheory.QFam ReciprocityTheory.ChartRestriction.L1
open scoped UpperHalfPlane nonZeroDivisors Matrix
set_option autoImplicit false
namespace GlobalTheory.RoadE.ConjLat
def intA (K : Type) [Field K] [NumberField K] : Subring (Af K) where
  carrier := {z | ∀ v, z v ∈ v.adicCompletionIntegers K}
  mul_mem' ha hb v := mul_mem (ha v) (hb v)
  one_mem' v := one_mem _
  add_mem' ha hb v := add_mem (ha v) (hb v)
  zero_mem' v := zero_mem _
  neg_mem' ha v := neg_mem (ha v)
section Quad
variable {K : Type} [Field K] [NumberField K]
def IsW (t : (Af K)ˣ) (θ κ₁ κ₂ : K) (D : ℕ) (W : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  (∃ w ∈ intA K, (t : Af K) * algebraMap K (Af K) κ₁ = algebraMap K (Af K) (W 0 0 * θ + W 0 1) + D * w) ∧
  (∃ w ∈ intA K, (t : Af K) * algebraMap K (Af K) κ₂ = algebraMap K (Af K) (W 1 0 * θ + W 1 1) + D * w)
variable {t : (Af K)ˣ} {θ κ₁ κ₂ : K}
end Quad
section Lat
variable {F : Type} [Field F] [NumberField F]
def vm (x : Fin 2 → F) (P : Matrix (Fin 2) (Fin 2) ℤ) : Fin 2 → F := x ᵥ* P.map (Int.cast : ℤ → F)
end Lat
end GlobalTheory.RoadE.ConjLat


