-- Prove2me | solution 1 for Formalism.L2.DIV.level_subgroup_finite_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:19:45.540982+00:00
-- url     : https://prove2.me/submissions/203119f7-189e-4ba8-8f81-46f1b40d486e

import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_5e.hex_1a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LevelSubgroupFiniteAdelicStandard
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_6a.hex_2c.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEasy
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Theorems.hex_00.hex_ad.Thm_Formalism_L2_DIV_base_level_eq_adelic_level
import Theorems.hex_42.hex_a4.Thm_Formalism_L2_DIV_level_finite_index
import Theorems.hex_79.hex_1e.Thm_Formalism_L2_DIV_Kg_le_lev
import Theorems.hex_f8.hex_fa.Thm_Formalism_L2_DIV_parLev_UA
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
namespace Formalism.L2.DIV
theorem _root_.solution : LevFiniteIndex := by
  classical
  intro F E _ _ _ _ _ _ hc LL _ n J L β D hβ
  have hb := base_level_eq_adelic_level F E hc n J L β hβ
  have hle : lev hc J β D ≤ levelAfL hc.sig J L := by
    rw [← hb]
    exact fun x hx => ⟨parLev_UA hx.1, parLev_St hx.1⟩
  refine ⟨hle, ?_⟩
  rw [← hb]
  have h1 := level_finite_index F E hc n J β (D.Pg ∪ D.Q)
  have h2 : Kg hc J β (D.Pg ∪ D.Q) ≤ lev hc J β D :=
    Kg_le_lev Finset.subset_union_left Finset.subset_union_right
  exact fun h0 => h1 (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.relIndex_dvd_of_le_left (UA hc J ⊓ St β) h2))
end Formalism.L2.DIV
