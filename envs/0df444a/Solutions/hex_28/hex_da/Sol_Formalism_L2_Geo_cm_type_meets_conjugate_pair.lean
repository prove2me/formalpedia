-- Prove2me | solution 1 for Formalism.L2.Geo.cm_type_meets_conjugate_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:36:56.416149+00:00
-- url     : https://prove2.me/submissions/f9b4d376-740a-42da-b6e9-c3d0d23ebf6b

import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Theorems.hex_e1.hex_9f.Thm_Formalism_L2_Geo_emb_mul_cc_comp
import Theorems.hex_7c.hex_da.Thm_Formalism_L2_Geo_mem_Psi_iff_mul_cc_notMem
import Theorems.hex_af.hex_c1.Thm_Formalism_L2_Geo_exists_tauEmb_iff
import Theorems.hex_e8.hex_8a.Thm_Formalism_BasicNotions_factEmb
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.FrobeniusOrbits
open Formalism Formalism.L2 Formalism.L2.Geo
namespace Formalism.L2.Geo
theorem _root_.solution {D : D7} (p : ℕ) [Fact p.Prime] (jc : DV.KW p →+* ℂ) (τ : DV.Emb D p) :
    τ ∈ DV.PsiOf D jc ↔ DV.cEmb D τ ∉ DV.PsiOf D jc := by
  obtain ⟨g, hg⟩ := (factEmb D.R D.host).1.2 (jc.comp τ)
  have h1 : τ ∈ DV.PsiOf D jc ↔ g ∈ D.R.Psi := by
    rw [← exists_tauEmb_iff D g, hg]; rfl
  have hc : jc.comp (DV.cEmb D τ) = D.host.emb (g * D.R.cc) := by
    rw [emb_mul_cc_comp, hg]; rfl
  have h2 : DV.cEmb D τ ∈ DV.PsiOf D jc ↔ g * D.R.cc ∈ D.R.Psi := by
    rw [← exists_tauEmb_iff D (g * D.R.cc), ← hc]; rfl
  rw [h1, h2]
  exact mem_Psi_iff_mul_cc_notMem g
end Formalism.L2.Geo
