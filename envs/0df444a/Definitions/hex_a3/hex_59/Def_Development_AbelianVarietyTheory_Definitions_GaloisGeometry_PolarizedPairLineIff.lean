-- Prove2me | Definitions.hex_a3.hex_59.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolarizedPairLineIff
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolarizedPairLineIff
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T09:30:14.077995+00:00
-- url     : https://prove2.me/theorems/a359ade7-904f-5898-a39a-b80e4497e844
-- title:
--   Polarized Pair Line Iff
-- statement:
--   Definitions and structural lemmas for Polarized Pair Line Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/PolarizedPairLineIff.lean

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
import Definitions.hex_39.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolarizedTwistAbsPow
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GalOfCusp
namespace GlobalTheory.ContraPair.Model
section
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
def sc (χ : HChar E) (o : Op E a) : ℂ := ((opMul χ o : ℂˣ) : ℂ) * opTriv o + opAdd χ o
abbrev line (ha : a ≤ 1) (χ : HChar E) : CuspSub E a := (CuspSub.triv E ha).twist χ
def gen (ha : a ≤ 1) (χ : HChar E) : (line ha χ).V :=
  (CuspSub.triv E ha).toTwist χ ⟨oneFn E a, Submodule.mem_span_singleton_self _⟩
def ev (π : CuspSub E a) : π.V →ₗ[ℂ] ℂ := (LinearMap.proj 1).comp ((Sm E a).subtype.comp π.V.subtype)
end
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {a : ℕ}
end GlobalTheory.ContraPair.Model
end


