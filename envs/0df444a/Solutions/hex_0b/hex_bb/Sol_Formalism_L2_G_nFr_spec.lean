-- Prove2me | solution 1 for Formalism.L2.G.nFr_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:22:49.786813+00:00
-- url     : https://prove2.me/submissions/1cc91f7e-667a-4241-aa64-933d8ca5df42

import Definitions.hex_43.hex_99.Def_Formalism_LocalToGlobal_GroupLattices_StdSubAtOfRing
import Definitions.hex_2c.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_FillInstRecEqWj
import Definitions.hex_20.hex_5e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatTies
import Definitions.hex_c9.hex_4b.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_LocPackC
import Theorems.hex_d6.hex_a8.Thm_Formalism_HC_Frame_addOrderOf_iotaInv
import Theorems.hex_86.hex_da.Thm_Formalism_L2_G_orderOf_zH


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G NumberField
open Formalism Formalism.L2 Formalism.L2.G
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.BasicNotions.factResChar
namespace Formalism.L2.G
theorem _root_.solution (D : D7) {T p : ℕ} (hg : GIdx D.host T p) : 2 ≤ nFr D p ∧ Even (nFr D p) := by
  obtain ⟨hp, -, -, hz, -, -⟩ := hg
  have hne : (Formalism.MainNotions.G.frobSet D p).Nonempty := by
    haveI : Fact p.Prime := ⟨hp⟩
    haveI : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
    obtain ⟨P, hPm, hPl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 D.host.E)
      (Ideal.span {(p : ℤ)})
    haveI : IsGalois ℚ D.host.E := D.host.galois
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (R := ℤ) (G := D.host.E ≃ₐ[ℚ] D.host.E) P
    exact ⟨_, P, hPm.isPrime, hPl, σ, hσ, rfl⟩
  obtain ⟨P, hP1, hP2, σ, hσ, hgal⟩ := Classical.epsilon_spec hne
  have hev : Even (orderOf (D.host.galE σ).2) := @hz P hP1 hP2 σ hσ
  rw [hgal] at hev
  have hA : addOrderOf (Formalism.MainNotions.G.hP D p) =
      orderOf (Classical.epsilon (fun g => g ∈ Formalism.MainNotions.G.frobSet D p)).2 := by
    unfold Formalism.MainNotions.G.hP
    exact Formalism.HC.Frame.addOrderOf_iotaInv _ _
  have hn : nFr D p = addOrderOf (Formalism.MainNotions.G.hP D p) := orderOf_zH _ _
  have hpos : 0 < orderOf (Classical.epsilon (fun g => g ∈ Formalism.MainNotions.G.frobSet D p)).2 := orderOf_pos _
  rw [hn, hA]
  refine ⟨?_, hev⟩
  obtain ⟨k, hk⟩ := hev
  rw [hk] at hpos ⊢
  omega
end Formalism.L2.G
