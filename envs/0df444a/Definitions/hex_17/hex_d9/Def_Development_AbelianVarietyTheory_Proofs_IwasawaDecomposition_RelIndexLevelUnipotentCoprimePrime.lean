-- Prove2me | Definitions.hex_17.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelIndexLevelUnipotentCoprimePrime
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelIndexLevelUnipotentCoprimePrime
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T02:20:50.084171+00:00
-- url     : https://prove2.me/theorems/17d9541f-c647-5d7b-8a8c-142beba0f331
-- title:
--   Rel Index Level Unipotent Coprime Prime
-- statement:
--   Definitions and structural lemmas for Rel Index Level Unipotent Coprime Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RelIndexLevelUnipotentCoprimePrime.lean

import Mathlib
import Definitions.hex_60.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceHeckeOperatorScalarOnSpherical
import Definitions.hex_d1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryFiniteAdelesSplitPlaceDecomposition
import Definitions.hex_18.hex_a5.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsLevel
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_e3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PinsCardIndexRanks
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.L2
open Formalism.AUTREP (GAf)
noncomputable section
namespace GlobalTheory.UniLevelIndex
open IsDedekindDomain.HeightOneSpectrum
section Count
variable (κ : Type) [Field κ] [Finite κ]
end Count
section Loc
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => NumberField.maximalRealSubfield L
variable (v : HeightOneSpectrum (𝓞 (NumberField.maximalRealSubfield L)))
def toVS : (v.adicCompletionIntegers L⁺).toSubring →+* v.adicCompletionIntegers L⁺ where
  toFun x := ⟨x.1, x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
def ofVS : v.adicCompletionIntegers L⁺ →+* (v.adicCompletionIntegers L⁺).toSubring where
  toFun x := ⟨x.1, x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
def redGL (n : ℕ) : GL (Fin n) (v.adicCompletionIntegers L⁺).toSubring →*
    GL (Fin n) (IsLocalRing.ResidueField (v.adicCompletionIntegers L⁺)) :=
  Matrix.GeneralLinearGroup.map ((IsLocalRing.residue (v.adicCompletionIntegers L⁺)).comp (toVS v))
end Loc
section Main
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => NumberField.maximalRealSubfield L
end Main
end GlobalTheory.UniLevelIndex


