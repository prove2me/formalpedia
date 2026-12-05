-- Prove2me | solution 1 for GlobalTheory.FinTrig.lev_of_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:04:02.478249+00:00
-- url     : https://prove2.me/submissions/a9a0face-1971-4d77-ac73-4dec44a35576

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_93.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntLevelSchwartzBruhatFiniteAdelicStatement
import Definitions.hex_5b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardCharSeparatesIntegralFiniteAdelesStatement
import Definitions.hex_d3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTrigPolynomialAnnihilatingAdelicSchwartz
import Theorems.hex_8f.hex_0b.Thm_GlobalTheory_FinTrig_int_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.FinTrig
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
local notation "Ô" => GroundTheory.Global.integralFiniteAdeles (𝓞 F) F
theorem solution {d e : 𝓞 F} (he : e ≠ 0) {u : κ → FiniteAdeleRing (𝓞 F) F} (h : Lev (d * e) u) :
    Lev d u := by
  exact fun i => by
    have he' : (e : F) ≠ 0 := by exact_mod_cast he
    have e1 : algebraMap F (FiniteAdeleRing (𝓞 F) F) ((d : F)⁻¹) * u i =
        algebraMap F _ (e : F) * (algebraMap F _ (((d * e : 𝓞 F) : F))⁻¹ * u i) := by
      rw [← mul_assoc, ← map_mul]
      congr 2
      push_cast
      rw [mul_inv, mul_left_comm, mul_inv_cancel₀ he', mul_one]
    rw [e1]
    exact mul_mem (int_mem e) (h i)
