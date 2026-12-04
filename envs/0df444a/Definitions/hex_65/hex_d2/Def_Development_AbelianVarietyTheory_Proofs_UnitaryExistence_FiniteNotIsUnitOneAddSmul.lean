-- Prove2me | Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T16:20:22.181958+00:00
-- url     : https://prove2.me/theorems/65d24bef-2468-5926-a029-adf985296140
-- title:
--   Finite Not Is Unit One Add Smul
-- statement:
--   Definitions and structural lemmas for Finite Not Is Unit One Add Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/FiniteNotIsUnitOneAddSmul.lean

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_AdmissibleHarmonicLattice
import Definitions.hex_ca.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPowLeHalfPart
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_f4.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsForallAbvSubLt
import Theorems.hex_8a.hex_28.Thm_GlobalTheory_SelfDualGenus_locConj_locConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GenusSelfDual
open NumberField IsDedekindDomain Polynomial
open scoped Matrix
section Cayley
variable {M : Type*} [Ring M] [StarRing M]
end Cayley
section Matrices
variable {n : Type} [Fintype n] [DecidableEq n]
end Matrices
section Local
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus IsLocalRing
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
@[reducible] def locStar : StarRing (LocAlg v) where
  star := locConj v
  star_involutive := locConj_locConj v
  star_mul x y := by rw [map_mul, mul_comm]
  star_add := map_add _
end Local
section Genus
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleHarmonicLattice
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end Genus
end GlobalTheory.GenusSelfDual


