-- Prove2me | solution 1 for GlobalTheory.BorelChar.prod_reflect_eq_prod_ite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:32:50.331133+00:00
-- url     : https://prove2.me/submissions/59ed0434-e037-46e9-b78b-9acbf8f445e0

import Mathlib
import Definitions.hex_49.hex_54.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameEx
import Definitions.hex_56.hex_96.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameExBor
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_e9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NormDiagEqNormBdiag
import Definitions.hex_3b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ProdSplitConjugateEmbeddings
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
noncomputable section
open GlobalTheory GlobalTheory.BorelChar
namespace GlobalTheory.BorelChar
theorem _root_.solution (m p0 r : ℕ) (hm : m = p0) (hp : p0 ≤ r) (f : ℕ → ℂ) :
    ∏ i : Fin m, f (p0 - 1 - i) = ∏ j : Fin r, (if (j : ℕ) < p0 then f j else 1) := by
  subst hm
  have h1 : ∏ j : Fin r, (if (j : ℕ) < m then f j else 1) =
      ∏ j ∈ Finset.range r, (if j < m then f j else 1) :=
    Fin.prod_univ_eq_prod_range (fun j => if j < m then f j else 1) r
  have h2 : ∏ i : Fin m, f (m - 1 - i) = ∏ i ∈ Finset.range m, f (m - 1 - i) :=
    Fin.prod_univ_eq_prod_range (fun i => f (m - 1 - i)) m
  have h3 : r = m + (r - m) := by omega
  rw [h1, h2, Finset.prod_range_reflect f m, h3, Finset.prod_range_add]
  have h4 : ∏ x ∈ Finset.range (r - m), (if m + x < m then f (m + x) else 1) = 1 :=
    Finset.prod_eq_one (fun j _ => if_neg (by omega))
  rw [h4, mul_one]
  exact Finset.prod_congr rfl (fun j hj => (if_pos (Finset.mem_range.1 hj)).symm)
end GlobalTheory.BorelChar
