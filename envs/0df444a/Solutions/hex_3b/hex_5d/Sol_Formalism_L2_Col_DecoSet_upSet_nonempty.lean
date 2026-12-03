-- Prove2me | solution 1 for Formalism.L2.Col.DecoSet.upSet_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:59:50.841165+00:00
-- url     : https://prove2.me/submissions/63a18cc1-39c4-419f-8897-613beff822b9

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
namespace DecoSet
theorem _root_.solution (d : DecoSet E n ST SG) (P : ST) (hP : MoveHyp ST SG P) {q : 𝓞 E}
    (hq : q ∈ P.1.asIdeal) (hq2 : q ∉ P.1.asIdeal ^ 2) : (d.upSet P q).Nonempty := by
  obtain ⟨x, hx, hfx⟩ := d.2.f_ne P
  haveI := P.1.isMaximal
  letI := Ideal.Quotient.field P.1.asIdeal
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective ((d.1.f P x)⁻¹)
  have hx1 : d.1.f P (c • x) = 1 := by
    rw [d.2.f_smul P c x (mem_localized_of_mem _ _ hx), hc, inv_mul_cancel₀ hfx]
  exact ⟨⟨d.1.up P q (c • x), d.2.up P hP hq hq2 (Submodule.smul_mem _ c hx) hx1⟩,
    c • x, Submodule.smul_mem _ c hx, hx1, rfl⟩
end DecoSet
end Formalism.L2.Col
