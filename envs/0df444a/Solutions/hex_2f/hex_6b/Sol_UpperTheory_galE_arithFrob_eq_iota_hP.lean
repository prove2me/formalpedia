-- Prove2me | solution 1 for UpperTheory.galE_arithFrob_eq_iota_hP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:18:21.633606+00:00
-- url     : https://prove2.me/submissions/635f9756-d9a9-4ece-9374-bc6503d4ab89

import Mathlib
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_ab.hex_63.Def_Development_AutomorphicArithmetic_OrbitLabellings_GalEArithFrobEqIotaHP
import Theorems.hex_c8.hex_1d.Thm_Formalism_BasicNotions_primeClass_eq_inert_iff_symbols
import Theorems.hex_30.hex_af.Thm_Formalism_FrobeniusOrbits_hostClasses
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7b.hex_cf.Thm_Formalism_HC_Frame_orderOf_iota
import Theorems.hex_0e.hex_7e.Thm_Formalism_HC_HostAx_frob_iff
import Theorems.hex_ac.hex_d0.Thm_Formalism_HC_HostAx_hostClasses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open scoped BigOperators
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Classical
namespace UpperTheory
theorem _root_.solution :
    ∀ (D : D7) (p : ℕ), p.Prime → IsResidueClassZero D p →
    ∀ (P : Ideal (𝓞 D.host.E)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})] (σ : D.host.E ≃ₐ[ℚ] D.host.E), IsArithFrobAt ℤ σ P →
    D.host.galE σ = (Formalism.FrobeniusOrbits.c0, D.R.iota (hP D p)) ∧ orderOf (D.host.galE σ).2 = addOrderOf (hP D p) := by
  intro D p hp hc P hP1 hP2 σ hσ
  have hcl : primeClass D.host.toHostRaw p = PrimeClass.inertClass := hc
  obtain ⟨hN, hj, hps⟩ := (primeClass_eq_inert_iff_symbols hp).1 hcl
  haveI : Fact p.Prime := ⟨hp⟩
  have hcop : Nat.Coprime p D.host.condN := hp.coprime_iff_not_dvd.2 hN
  have hne : ∃ g, g ∈ frobSet D p := ⟨_, P, hP1, hP2, σ, hσ, rfl⟩
  obtain ⟨P', hP'1, hP'2, σ', hσ', hg⟩ := Classical.epsilon_spec hne
  have e1 := (D.host.frob_iff p hcop P σ).1 hσ
  have e2 := (D.host.frob_iff p hcop P' σ').1 hσ'
  have h1 : (D.host.galE σ).1 = Formalism.FrobeniusOrbits.c0 := (D.host.hostClasses p hN P σ hσ).2.2.2 ⟨hj, hps⟩
  have h2 : (D.host.galE σ).2 = D.R.iota (hP D p) := by
    unfold hP
    rw [Formalism.HC.Frame.iota_iotaInv, ← hg, e1, e2]
  exact ⟨Prod.ext h1 h2, by rw [h2, Formalism.HC.Frame.orderOf_iota]⟩
end UpperTheory
