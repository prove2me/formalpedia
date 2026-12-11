-- Prove2me | Definitions.hex_33.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalizedLatticeEqOfAdelicMatricesAgreeAtPlace
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalizedLatticeEqOfAdelicMatricesAgreeAtPlace
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T21:25:16.865206+00:00
-- url     : https://prove2.me/theorems/335d3e74-9462-5b76-8d81-75a48a53cead
-- title:
--   Localized Lattice Eq Of Adelic Matrices Agree At Place
-- statement:
--   Definitions and structural lemmas for Localized Lattice Eq Of Adelic Matrices Agree At Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalizedLatticeEqOfAdelicMatricesAgreeAtPlace.lean

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_70.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeLocalizationCompanionLatticeEqOfLocalizatioStatement
import Definitions.hex_e8.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicMatrixOneAtPlaceScaledPreservesCompletedLaStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a1.hex_cc.Thm_Formalism_L2_DIV_IsAbsIrrChar_isIntegral
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open Formalism.UG (bc prV)
open Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat
open scoped TensorProduct Matrix
namespace GlobalTheory.LatAway
end GlobalTheory.LatAway
namespace GlobalTheory.LatAway
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.Forms
def placeUnder {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (Q : HeightOneSpectrum (𝓞 E)) : HeightOneSpectrum (𝓞 F) where
  asIdeal := Q.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E))
  isPrime := Ideal.IsPrime.comap _
  ne_bot := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot Q.ne_bot
    exact Ideal.comap_ne_bot_of_integral_mem hx0 hx (Algebra.IsIntegral.isIntegral x)
end GlobalTheory.LatAway


