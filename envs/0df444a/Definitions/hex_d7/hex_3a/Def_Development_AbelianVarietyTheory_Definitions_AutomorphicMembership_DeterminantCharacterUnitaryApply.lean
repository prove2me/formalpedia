-- Prove2me | Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DeterminantCharacterUnitaryApply
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DeterminantCharacterUnitaryApply
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T03:37:51.099354+00:00
-- url     : https://prove2.me/theorems/d73a0b96-5386-5477-872f-dafc00a2d228
-- title:
--   Determinant Character Unitary Apply
-- statement:
--   Definitions and structural lemmas for Determinant Character Unitary Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/DeterminantCharacterUnitaryApply.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_92.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowEqOneOfUnitary
import Theorems.hex_6f.hex_3e.Thm_GlobalTheory_MemberDetLaws_det_laws

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
namespace GlobalTheory.Mem.Chr.DetGroupModel
section General
variable {L : Type} [Field L] [NumberField L]
def valAt (w : HeightOneSpectrum (𝓞 L)) : Ideles L →* WithZero (Multiplicative ℤ) where
  toFun a := Valued.v ((a : AdeleRing (𝓞 L) L).2 w)
  map_one' := by
    show Valued.v (1 : w.adicCompletion L) = 1
    exact map_one _
  map_mul' a b := by
    show Valued.v ((a : AdeleRing (𝓞 L) L).2 w * (b : AdeleRing (𝓞 L) L).2 w) = _
    exact map_mul _ _ _
end General
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)
def pack : DtPack H :=
  letI := H.cmStar
  { Dt := ℂˣ
    muTil := fun _ => MonoidHom.id _
    chiD := MonoidHom.id _
    UO := ⊥
    chiD_UO := fun _ hx => Subgroup.mem_bot.1 hx
    e1Dt := (GlobalTheory.MemberDetLaws.det_laws R H).choose
    rest_detCharacter_on_unitary_eq := fun z => by
      have h := (GlobalTheory.MemberDetLaws.det_laws R H).choose_spec.choose_spec.1 z
      rw [finprod_eq_prod_of_fintype] at h
      exact h
    relDet := (GlobalTheory.MemberDetLaws.det_laws R H).choose_spec.choose
    relDet_self := (GlobalTheory.MemberDetLaws.det_laws R H).choose_spec.choose_spec.2.1
    relDet_mul := (GlobalTheory.MemberDetLaws.det_laws R H).choose_spec.choose_spec.2.2.1
    relDet_smul := (GlobalTheory.MemberDetLaws.det_laws R H).choose_spec.choose_spec.2.2.2 }
end GlobalTheory.Mem.Chr.DetGroupModel


