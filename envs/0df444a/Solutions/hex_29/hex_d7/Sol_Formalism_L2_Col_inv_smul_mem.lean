-- Prove2me | solution 1 for Formalism.L2.Col.inv_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:51:19.785157+00:00
-- url     : https://prove2.me/submissions/5798efcd-fd4a-4ecb-bd7b-8173ea1e94bc

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_e3.hex_e6.Thm_Formalism_HermitianLatticesTheory_neighbourConstruct_mem_inv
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
theorem _root_.solution {P : Ideal (𝓞 E)} {N : Submodule (𝓞 E) (Sp E n)} {a : E}
    (ha : a ∈ invIdeal (K := E) P) {z : Sp E n} (hz : z ∈ P • N) : a • z ∈ N := by
  have ha' := neighbourConstruct_mem_inv.mp ha
  refine Submodule.smul_induction_on hz ?_ ?_
  · intro p hp y hy
    obtain ⟨r, hr⟩ := ha' p hp
    have e : a • p • y = r • y := by
      rw [← algebraMap_smul E r y, hr, ← algebraMap_smul E p y, smul_smul, mul_comm]
    rw [e]
    exact Submodule.smul_mem _ r hy
  · intro y y' hy hy'
    rw [smul_add]
    exact Submodule.add_mem _ hy hy'
end Formalism.L2.Col
