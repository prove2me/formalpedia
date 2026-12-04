-- Prove2me | Definitions.hex_24.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTwoReadings
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTwoReadings
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T15:24:21.452825+00:00
-- url     : https://prove2.me/theorems/248421c5-f889-58f3-b905-a8e1e106a5e1
-- title:
--   Exists Two Readings
-- statement:
--   Definitions and structural lemmas for Exists Two Readings, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTwoReadings.lean

import Mathlib
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_8b.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TwistBaseCoefficientRingResidueFieldFinite
import Definitions.hex_ab.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsValueTiedOfIsToricElt
import Definitions.hex_e1.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LambdaDataAtSide
import Definitions.hex_fd.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelLeConjugateSplit
import Definitions.hex_b3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitsInCMFieldPlaceBelowOfCompletelySplit
import Definitions.hex_ff.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToricLam0UnitaryTrivOnMaxRealSubfield
import Definitions.hex_c0.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConductorExponentAtPlaces
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LamTie.TrueList
section Local
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.CMVal.Euler GlobalTheory.CMVal.Euler.SplitPair GlobalTheory.LamTie.ConjLevel
variable {E : Type} [Field E] [NumberField E]
def TeichTriv (χ : Formalism.L2.Host.HChar E) (v : HeightOneSpectrum (𝓞 E)) : Prop :=
  ∀ x : (v.adicCompletion E)ˣ, x ^ (Ideal.absNorm v.asIdeal - 1) = 1 → χ.loc v x = 1
end Local
section Global
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.CMVal GlobalTheory.ToricDenom GlobalTheory.ToricRational
open GlobalTheory.HeckeGal GlobalTheory.GalChar GlobalTheory.HeightCounting
attribute [local instance 10000] GlobalTheory.GalChar.isTorsionFree_field
variable {D : D7} {N : NData D.R D.host D.what₂}
abbrev Idx (R : Ranks) : Type := Fin R.m × Fin R.m × {s : ℕ // 1 ≤ s ∧ s ≤ BlochKatoReduction.Gen.NFun R + 1} × Bool
instance (n : ℕ) : Fintype {s : ℕ // 1 ≤ s ∧ s ≤ n} := Fintype.subtype (Finset.Icc 1 n) fun _ => Finset.mem_Icc
end Global
end GlobalTheory.LamTie.TrueList


