-- Prove2me | solution 1 for GlobalTheory.OffIdem.exists_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:26:24.837483+00:00
-- url     : https://prove2.me/submissions/359387cd-8134-47bd-90dd-3a876d5a54b9

import Mathlib
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_f3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulOfResSNeOne
import Definitions.hex_5c.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneSubIdempotentSmulMemLattice
import Theorems.hex_3e.hex_e8.Thm_GlobalTheory_OffIdem_idemSum_mul_idemAt
import Theorems.hex_9f.hex_d9.Thm_GlobalTheory_OffIdem_exists_eq_mul_of_mul_eq_zero
import Theorems.hex_66.hex_a5.Thm_GlobalTheory_OffIdem_one_sub_mul_self
import Theorems.hex_f7.hex_2b.Thm_GlobalTheory_OffIdem_mul_one_sub
import Theorems.hex_12.hex_3b.Thm_GlobalTheory_OffIdem_mul_ringHom_mul_ringHom_inv_cancel
import Theorems.hex_86.hex_06.Thm_GlobalTheory_AdIdem_idempotent_mem_intAE
import Theorems.hex_19.hex_77.Thm_GlobalTheory_IdemRes_resS_idem_eq_one
import Theorems.hex_24.hex_f6.Thm_GlobalTheory_IdemRes_toEAf_mem_of_finPart
import Theorems.hex_29.hex_71.Thm_GlobalTheory_PlaceDatum_finPart_mem_of_toEAf
import Theorems.hex_18.hex_e1.Thm_GlobalTheory_PlaceDatum_idemSum_mul_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.OffIdem
namespace GlobalTheory.OffIdem
theorem _root_.solution {D : D7} {e : AE D} {P : Finset (Formalism.L2.DIV.Pl D.host.E)} (he : IsIdemSum e P) :
    ∃ y : 𝓞 D.host.E, (y : D.host.E) ≠ 0 ∧ (∀ PP ∈ P, y ∈ PP.asIdeal) ∧
      finPart D ((1 - e) * incA D ((y : D.host.E)⁻¹)) ∈ intAE D := by
  have h1 : e * e = e := GlobalTheory.PlaceDatum.idemSum_mul_self he
  have h2 : (1 - e) * (1 - e) = 1 - e := one_sub_mul_self (R := AE D) h1
  have hint : toEAf D (1 - e) ∈ Formalism.L2.Herm.intAf D.host.F D.host.E :=
    GlobalTheory.IdemRes.toEAf_mem_of_finPart (GlobalTheory.AdIdem.idempotent_mem_intAE D _ (by rw [← RingHom.map_mul, h2]))
  obtain ⟨y, hy0, hy, s, hs⟩ := exists_eq_mul_of_mul_eq_zero P ⟨toEAf D (1 - e), hint⟩
    (Subtype.ext (by change toEAf D (1 - e) * toEAf D (1 - e) = toEAf D (1 - e); rw [← RingHom.map_mul, h2]))
    fun PP hPP => by
      obtain ⟨a, ha, hae⟩ := idemSum_mul_idemAt he hPP
      obtain ⟨hai, ha1⟩ := GlobalTheory.IdemRes.resS_idem_eq_one D a PP ha
      refine ⟨_, ha1, Subtype.ext ?_⟩
      change toEAf D a * toEAf D (1 - e) = 0
      rw [← RingHom.map_mul, mul_one_sub (R := AE D) hae, RingHom.map_zero]
  have hs' : toEAf D (1 - e) = (s : Formalism.IndefR.Datum.EAf D) * eToEAf D (y : D.host.E) := congrArg Subtype.val hs
  have hy0' : (y : D.host.E) ≠ 0 := fun h => hy0 (RingOfIntegers.coe_eq_zero_iff.1 h)
  have h4 : toEAf D (incA D ((y : D.host.E)⁻¹)) = eToEAf D ((y : D.host.E)⁻¹) := rfl
  refine ⟨y, hy0', hy, GlobalTheory.PlaceDatum.finPart_mem_of_toEAf ?_⟩
  rw [RingHom.map_mul, h4, hs', mul_ringHom_mul_ringHom_inv_cancel (eToEAf D) _ hy0']
  exact s.2
end GlobalTheory.OffIdem
