-- Prove2me | solution 1 for Formalism.L2.Col.Deco.Ok.smul_mem_kerAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:59:14.422742+00:00
-- url     : https://prove2.me/submissions/4ae60567-1374-4fce-ac56-d246a5930520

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
theorem _root_.solution {d : Deco E n ST SG} (hd : d.Ok) (P : ST) {p : 𝓞 E}
    (hp : p ∈ P.1.asIdeal) {y : Sp E n} (hy : y ∈ d.N) : p • y ∈ d.kerAt P := by
  refine Submodule.subset_span ⟨Submodule.smul_mem _ p hy, ?_⟩
  rw [hd.f_smul P p y (mem_localized_of_mem P.1 d.N hy), Ideal.Quotient.eq_zero_iff_mem.mpr hp, zero_mul]
end Deco.Ok
end Formalism.L2.Col
