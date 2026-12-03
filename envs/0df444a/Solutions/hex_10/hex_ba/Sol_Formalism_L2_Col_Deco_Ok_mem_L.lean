-- Prove2me | solution 1 for Formalism.L2.Col.Deco.Ok.mem_L
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:59:10.142573+00:00
-- url     : https://prove2.me/submissions/fa56fb85-ab42-45e8-a3ee-ed06c8126d4b

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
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
theorem _root_.solution {d : Deco E n ST SG} (hd : d.Ok) (x : Sp E n) :
    x ∈ d.L ↔ x ∈ d.N ∧ ∀ P : ST, d.f P x = 0 := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact hy
    | zero => exact ⟨Submodule.zero_mem _, fun P => hd.f_zero P⟩
    | add y z _ _ hy hz =>
      refine ⟨Submodule.add_mem _ hy.1 hz.1, fun P => ?_⟩
      rw [hd.f_add P y (mem_localized_of_mem P.1 d.N hy.1) z (mem_localized_of_mem P.1 d.N hz.1), hy.2 P, hz.2 P,
        add_zero]
    | smul a y _ hy =>
      refine ⟨Submodule.smul_mem _ a hy.1, fun P => ?_⟩
      rw [hd.f_smul P a y (mem_localized_of_mem P.1 d.N hy.1), hy.2 P, mul_zero]
  · intro hx
    exact Submodule.subset_span hx
end Deco.Ok
end Formalism.L2.Col
