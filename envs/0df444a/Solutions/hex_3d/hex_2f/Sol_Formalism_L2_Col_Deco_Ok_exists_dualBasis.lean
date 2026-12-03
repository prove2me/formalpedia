-- Prove2me | solution 1 for Formalism.L2.Col.Deco.Ok.exists_dualBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:59:13.171589+00:00
-- url     : https://prove2.me/submissions/a8cde373-eae2-4c37-bb74-bac010928466

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace Deco.Ok
theorem _root_.solution {d : Deco E n ST SG} (hd : d.Ok) :
    ∃ e : ST → Sp E n, (∀ P, e P ∈ d.N) ∧ (∀ P, d.f P (e P) = 1) ∧
      ∀ P Q, Q ≠ P → d.f Q (e P) = 0 := by
  classical
  have hex : ∀ P : ST, ∃ e ∈ d.N, d.f P e = 1 ∧ ∀ Q : ST, Q ≠ P → d.f Q e = 0 := by
    intro P
    have hu : ∀ Q : ST, ∃ s : 𝓞 E, (Q ≠ P → s ∈ Q.1.asIdeal) ∧ s ∉ P.1.asIdeal := by
      intro Q
      by_cases hQ : Q = P
      · exact ⟨1, fun h => absurd hQ h, fun h1 => P.1.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)⟩
      · obtain ⟨s, hs1, hs2⟩ := exists_mem_notMem (P := Q.1) (Q := P.1) (fun h => hQ (Subtype.ext h))
        exact ⟨s, fun _ => hs1, hs2⟩
    choose s huQ huP using hu
    have htP : (∏ Q, s Q) ∉ P.1.asIdeal := by
      have hm : (∏ Q, s Q) ∈ P.1.asIdeal.primeCompl :=
        Submonoid.prod_mem _ fun Q _ => Ideal.mem_primeCompl_iff.mpr (huP Q)
      exact Ideal.mem_primeCompl_iff.mp hm
    have htQ : ∀ Q : ST, Q ≠ P → (∏ Q', s Q') ∈ Q.1.asIdeal := fun Q hQ => by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ Q)]
      exact Ideal.mul_mem_right _ _ (huQ Q hQ)
    obtain ⟨x, hx, hfx⟩ := hd.f_ne P
    haveI := P.1.isMaximal
    letI := Ideal.Quotient.field P.1.asIdeal
    have hy : d.f P ((∏ Q, s Q) • x) ≠ 0 := by
      rw [hd.f_smul P _ x (mem_localized_of_mem _ _ hx)]
      exact mul_ne_zero (fun h0 => htP (Ideal.Quotient.eq_zero_iff_mem.mp h0)) hfx
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective ((d.f P ((∏ Q, s Q) • x))⁻¹)
    have hyN : (∏ Q, s Q) • x ∈ d.N := Submodule.smul_mem _ _ hx
    refine ⟨c • (∏ Q, s Q) • x, Submodule.smul_mem _ c hyN, ?_, fun Q hQ => ?_⟩
    · rw [hd.f_smul P c _ (mem_localized_of_mem _ _ hyN), hc, inv_mul_cancel₀ hy]
    · rw [hd.f_smul Q c _ (mem_localized_of_mem _ _ hyN), hd.f_smul Q _ x (mem_localized_of_mem _ _ hx),
        Ideal.Quotient.eq_zero_iff_mem.mpr (htQ Q hQ), zero_mul, mul_zero]
  choose e he1 he2 he3 using hex
  exact ⟨e, he1, he2, fun P Q hQP => he3 P Q hQP⟩
end Deco.Ok
end Formalism.L2.Col
