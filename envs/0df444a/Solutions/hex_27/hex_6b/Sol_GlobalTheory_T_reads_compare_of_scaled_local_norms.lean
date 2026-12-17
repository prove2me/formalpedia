-- Prove2me | solution 1 for GlobalTheory.T.reads_compare_of_scaled_local_norms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:17:11.160908+00:00
-- url     : https://prove2.me/submissions/4e2519c7-d069-4d73-821f-7e5a8265626f

import Mathlib
import Definitions.hex_04.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadsCompareOfScaledLocalNorms
import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_1c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadsCompareOfScaledLocalNormsStatement
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_da.hex_34.Thm_GlobalTheory_LatChain_isEqn_pow_div_of_reads
import Theorems.hex_3f.hex_3d.Thm_GlobalTheory_SS_Translates_Ext_div
import Theorems.hex_1b.hex_f1.Thm_GlobalTheory_SectionCount_PolyHom_div
import Theorems.hex_78.hex_42.Thm_GlobalTheory_WeightGen_HasGen_div
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat GlobalTheory.LatChain Filter Topology
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (C : CxSt F) (V : Cover Y) (M : HermLB V.p) (lg : ∀ v : HeightOneSpectrum (𝓞 F), TrueGeo.Ext v → AlgPt Y → ℝ) (r : M.B.ι → V.X.functionFieldˣ) (hr : IsRatSec M.B r), NormsX V M lg r hr → ∀ (p m : ℕ), p.Prime → ∀ (A A' : Adl C Y) (c c' : V.X → V.X.functionFieldˣ), A'.D = A.D → Reads V p A c → Reads V p A' c' → (∀ v, resP v = p → ∀ e y, lg v e y = (m : ℝ) * (A.lg v e y - A'.lg v e y)) → ∀ x, Ov p x → (M.div hr).IsEqn x ((c x / c' x) ^ m) := by
  first | exact @GlobalTheory.LatChain.isEqn_pow_div_of_reads | exact GlobalTheory.LatChain.isEqn_pow_div_of_reads | (intros; apply GlobalTheory.LatChain.isEqn_pow_div_of_reads <;> assumption)
end _root_.GlobalTheory.T
