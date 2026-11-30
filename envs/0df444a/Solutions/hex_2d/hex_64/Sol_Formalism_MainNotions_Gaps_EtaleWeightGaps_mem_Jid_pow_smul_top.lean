-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.mem_Jid_pow_smul_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:16:15.07007+00:00
-- url     : https://prove2.me/submissions/a80de84e-f7dc-4542-8c69-15cad97a1a30

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_76.hex_1d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RestrictionEqZeroIffMemVanishingFiltration
import Theorems.hex_cb.hex_02.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_mem_JHs
import Theorems.hex_7f.hex_d3.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Jid_pow_smul_HK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution {u : WeightFamilies.Wt D j} {a : ℕ} {x : ↥(HK X la w u)} :
    x ∈ Jid X la w ^ a • (⊤ : Submodule ↥(Frac0 X la w) ↥(HK X la w u)) ↔
      ∃ n : ℕ, ∃ m ∈ Mon X la w u a n, (x : Lw X la w) = frac X la w (n + a) m := by
  rw [← mem_JHs, ← Jid_pow_smul_HK]
  have h : (Jid X la w ^ a • (⊤ : Submodule ↥(Frac0 X la w) ↥(HK X la w u))).map (HK X la w u).subtype =
      Jid X la w ^ a • HK X la w u := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
  rw [← h]
  exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hxy⟩ => (Subtype.ext hxy : y = x) ▸ hy⟩
end Formalism.MainNotions.Gaps.EtaleWeightGaps
